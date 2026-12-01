(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Conditional formatting: a list of (predicate, format) rules
   applied to cells in a range.  The kernel value is untouched;
   only the rendering layer consults these rules. *)

From Stdlib Require Import List Bool BinInt.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Inductive CondPred : Type :=
  | CPGtZ : Z -> CondPred                  (* Highlight when value > n *)
  | CPLtZ : Z -> CondPred                  (* Highlight when value < n *)
  | CPEqZ : Z -> CondPred                  (* Highlight when value = n *).

Record CondRule : Type := mkCondRule
  { cr_tl   : CellRef
  ; cr_br   : CellRef
  ; cr_pred : CondPred
  ; cr_color_rgb : Z }.

Definition CondRules : Type := list CondRule.

Definition no_cond_rules : CondRules := [].

Definition apply_cond_pred (p : CondPred) (v : Z) : bool :=
  match p with
  | CPGtZ n => Z.gtb v n
  | CPLtZ n => Z.ltb v n
  | CPEqZ n => Z.eqb v n
  end.

Theorem cond_pred_gt_smoke :
  apply_cond_pred (CPGtZ 5%Z) 10%Z = true.
Proof. reflexivity. Qed.

Theorem cond_pred_lt_smoke :
  apply_cond_pred (CPLtZ 5%Z) 3%Z = true.
Proof. reflexivity. Qed.

Theorem cond_pred_eq_smoke :
  apply_cond_pred (CPEqZ 5%Z) 5%Z = true.
Proof. reflexivity. Qed.

(* Exactly one of the three predicates on [n] holds for any value. *)
Theorem cond_preds_partition : forall n v,
  orb (orb (apply_cond_pred (CPLtZ n) v) (apply_cond_pred (CPEqZ n) v))
      (apply_cond_pred (CPGtZ n) v) = true
  /\ andb (apply_cond_pred (CPLtZ n) v) (apply_cond_pred (CPEqZ n) v) = false
  /\ andb (apply_cond_pred (CPLtZ n) v) (apply_cond_pred (CPGtZ n) v) = false
  /\ andb (apply_cond_pred (CPEqZ n) v) (apply_cond_pred (CPGtZ n) v) = false.
Proof.
  intros n v. simpl.
  destruct (Z.compare_spec v n) as [H|H|H].
  - subst. rewrite Z.ltb_irrefl, Z.eqb_refl, Z.gtb_ltb, Z.ltb_irrefl.
    repeat split.
  - rewrite (proj2 (Z.ltb_lt v n) H).
    rewrite (proj2 (Z.eqb_neq v n) (Z.lt_neq _ _ H)).
    rewrite Z.gtb_ltb, (proj2 (Z.ltb_ge n v) (Z.lt_le_incl _ _ H)).
    repeat split.
  - rewrite (proj2 (Z.ltb_ge v n) (Z.lt_le_incl _ _ H)).
    rewrite (proj2 (Z.eqb_neq v n) (not_eq_sym (Z.lt_neq _ _ H))).
    rewrite Z.gtb_ltb, (proj2 (Z.ltb_lt n v) H).
    repeat split.
Qed.
