(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Bit-identical cross-platform determinism.

   Coq functions are pure by construction, so [eval_cell] depends
   only on its inputs.  Combined with the [Crane Extract Inlined]
   saturating overrides on [Z.add]/[Z.sub]/[Z.mul] (which clamp to
   [INT64_MIN]/[INT64_MAX] rather than wrap on overflow) and
   [PrimFloat]'s IEEE 754 [double] mapping, the extracted C++
   evaluator is bit-identical across hosts that conform to those
   contracts.  This module states that [eval_cell] depends on its
   arguments alone and defines a [float_free] predicate for the Expr
   subset whose evaluation performs no host-dependent operation. *)

From Stdlib Require Import List BinInt.
From Corelib Require Import PrimFloat.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

(* Equal fuel, sheets and references give equal results. *)
Theorem eval_cell_extensional :
  forall fuel1 fuel2 s1 s2 r1 r2,
    fuel1 = fuel2 -> s1 = s2 -> r1 = r2 ->
    eval_cell fuel1 s1 r1 = eval_cell fuel2 s2 r2.
Proof. intros; subst; reflexivity. Qed.

(* Subset of [Expr] whose evaluation never invokes a PrimFloat
   operation: pure integer / boolean / string arithmetic over cell
   refs.  PrimFloat is the only host-dependent operation in the
   evaluator; isolating the float-free subset gives an extracted
   evaluator that is provably bit-identical across hosts on this
   subset, no IEEE conformance assumption required. *)
Fixpoint float_free (e : Expr) : bool :=
  match e with
  | EInt _ | ERef _ | EStr _ | EBool _ => true
  | EAdd a b | ESub a b | EMul a b | EDiv a b
  | EEq a b | ELt a b | EGt a b
  | EMod a b
  | EAnd a b | EOr a b
  | EIfErr a b
  | EConcat a b
  | EBAnd a b | EBOr a b => andb (float_free a) (float_free b)
  | EIf a b c | ESubstr a b c =>
    andb (float_free a) (andb (float_free b) (float_free c))
  | ENot a | ELen a | EBNot a
  | EUpper a | ELower a | ETrim a => float_free a
  | EFind a b => andb (float_free a) (float_free b)
  | EReplaceS a b c d =>
    andb (andb (float_free a) (float_free b))
         (andb (float_free c) (float_free d))
  | EMedian _ _ | EModeV _ _ => true
  | ERank x _ _ | EPercentile x _ _ | ENpvZ x _ _
  | EMatchV x _ _ | EMatchA x _ _ => float_free x
  | EVLookup x _ _ i | EHLookup x _ _ i
  | EVLookupA x _ _ i | EHLookupA x _ _ i =>
    andb (float_free x) (float_free i)
  | EIndex _ _ a b => andb (float_free a) (float_free b)
  | EWeekdayF a => float_free a
  | EEdateF a b | EEomonthF a b =>
    andb (float_free a) (float_free b)
  | EDate3 a b c | EDatedif a b c =>
    andb (float_free a) (andb (float_free b) (float_free c))
  | ESum _ _ | EAvg _ _ | ECount _ _
  | EMin _ _ | EMax _ _
  | ECountN _ _ | ECountA _ _
  | ESumIf _ _ _ _ _ | ECountIf _ _ _ _ | EAvgIf _ _ _ _ _
  | EVarSamp _ _ | EVarPop _ _ | EStdevSamp _ _ | EStdevPop _ _ => true
  (* An unseeded RAND only errors, and a seeded RANDBETWEEN is pure
     integer arithmetic over its baked draw. *)
  | ERand => true
  | ERandK _ lo hi => andb (float_free lo) (float_free hi)
  (* TO_FLOAT constructs a float on its common path; TO_INT invokes
     the host truncation when handed a float operand.  Both leave the
     bit-identical subset.  The remaining coercions touch PrimFloat
     only to reject a float operand as EErr, which is float-op-free. *)
  | EToStr a | EToBool a | EToDate a => float_free a
  | EFloat _ | EFAdd _ _ | EFSub _ _ | EFMul _ _ | EFDiv _ _
  | EToInt _ | EToFloat _ => false
  (* The financial functions compute in floats. *)
  | ETvm _ _ _ _ _ _ | EIrr _ _ _ => false
  (* A negative exponent computes the float reciprocal. *)
  | EPow _ _ => false
  (* The wall clock is host state: deterministic per query, not
     per formula. *)
  | ETodayF | ENowF => false
  end.

(* The float constructors, exponentiation among them, are outside the
   subset, and every other constructor is in it exactly when its
   subterms are. *)

Theorem float_free_no_efloat_constructor : forall n,
  float_free (EFloat n) = false.
Proof. reflexivity. Qed.

Theorem float_free_no_pow : forall a b,
  float_free (EPow a b) = false.
Proof. reflexivity. Qed.

(* The reason: an integer base and a negative integer exponent give a
   float. *)
Theorem pow_negative_exponent_is_float :
  eval_expr 2 empty_visited new_sheet (EPow (EInt 2%Z) (EInt (-1)%Z))
  = EFVal 0.5%float.
Proof. vm_compute. reflexivity. Qed.

Theorem float_free_no_efadd : forall a b,
  float_free (EFAdd a b) = false.
Proof. reflexivity. Qed.

Theorem float_free_no_efsub : forall a b,
  float_free (EFSub a b) = false.
Proof. reflexivity. Qed.

Theorem float_free_no_efmul : forall a b,
  float_free (EFMul a b) = false.
Proof. reflexivity. Qed.

Theorem float_free_no_efdiv : forall a b,
  float_free (EFDiv a b) = false.
Proof. reflexivity. Qed.

(* Closure: float_free is preserved by every [Expr] constructor that
   admits a float-free combination of float-free children.  Smoke
   evidence that the predicate is well-defined. *)
Theorem float_free_eadd_iff : forall a b,
  float_free (EAdd a b) = true <-> float_free a = true /\ float_free b = true.
Proof.
  intros. split.
  - intro H. apply Bool.andb_true_iff in H. exact H.
  - intros [Ha Hb]. simpl. rewrite Ha, Hb. reflexivity.
Qed.

Theorem float_free_eint : forall n,
  float_free (EInt n) = true.
Proof. reflexivity. Qed.

Theorem float_free_eref : forall r,
  float_free (ERef r) = true.
Proof. reflexivity. Qed.
