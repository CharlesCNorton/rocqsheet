(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* The specification the C++ formula::eval_iter evaluator is tested
   against.  [spec_value] is the integer [eval_cell] gives at
   DEFAULT_FUEL; tests/kernel_test.cpp and tests/torture_test.cpp
   compare the C++ evaluator with the extracted [eval_cell] on a
   corpus of formulas.  The theorems here relate [spec_value] to the
   Coq small-step machine of [RocqsheetCofix], whose continuation
   stack has the same shape as the C++ evaluator's, case by case. *)

From Stdlib Require Import BinInt.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import Rocqsheet.

(* The value the C++ evaluator must reproduce when it returns an
   integer. *)
Definition spec_value (s : Sheet) (r : CellRef) : option Z :=
  match eval_cell DEFAULT_FUEL s r with
  | EVal v => Some v
  | _ => None
  end.

(* Smoke: spec_value at a literal cell. *)
Theorem spec_value_lit :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r (CLit 42%Z) in
  spec_value s r = Some 42%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem spec_value_empty :
  let r := mkRef 0 0 in
  spec_value new_sheet r = Some 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem spec_value_divzero :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EDiv (EInt 1%Z) (EInt 0%Z))) in
  spec_value s r = None.
Proof. vm_compute. reflexivity. Qed.

(* --- Correspondence with the auditable Coq cofix machine --------- *)

(* The cofix machine in [RocqsheetCofix] keeps its continuations on a
   stack as the C++ evaluator does.  The theorems below relate it to
   [spec_value] for empty and literal cells, constant formulas and a
   division by zero. *)

From Rocqsheet Require Import RocqsheetCofix.

Theorem cofix_corresponds_empty :
  forall s r,
    get_cell s r = CEmpty ->
    run_n 1 (eval_cell_co s r) = Some (Some 0%Z) /\
    spec_value s r = Some 0%Z.
Proof.
  intros s r Hempty. split.
  - unfold eval_cell_co. rewrite Hempty. reflexivity.
  - unfold spec_value. unfold eval_cell. rewrite Hempty. reflexivity.
Qed.

Theorem cofix_corresponds_lit :
  forall s r n,
    get_cell s r = CLit n ->
    run_n 1 (eval_cell_co s r) = Some (Some n) /\
    spec_value s r = Some n.
Proof.
  intros s r n Hlit. split.
  - unfold eval_cell_co. rewrite Hlit. reflexivity.
  - unfold spec_value. unfold eval_cell. rewrite Hlit. reflexivity.
Qed.

Theorem cofix_spec_correspondence_eint :
  forall s r n,
    get_cell s r = CForm (EInt n) ->
    spec_value s r = Some n /\
    run_n 50 (eval_cell_co s r) = Some (Some n).
Proof.
  intros s r n Hform. split.
  - unfold spec_value, eval_cell. rewrite Hform. reflexivity.
  - unfold eval_cell_co. rewrite Hform. reflexivity.
Qed.

Theorem cofix_spec_correspondence_div_zero :
  forall s r,
    get_cell s r = CForm (EDiv (EInt 1%Z) (EInt 0%Z)) ->
    spec_value s r = None /\
    run_n 50 (eval_cell_co s r) = Some None.
Proof.
  intros s r Hform. split.
  - unfold spec_value, eval_cell. rewrite Hform. reflexivity.
  - unfold eval_cell_co. rewrite Hform. reflexivity.
Qed.

(* The empty and literal cases together. *)
Theorem eval_iter_correspondence_basic :
  forall s r,
    (get_cell s r = CEmpty ->
     run_n 1 (eval_cell_co s r) = Some (Some 0%Z) /\
     spec_value s r = Some 0%Z) /\
    (forall n, get_cell s r = CLit n ->
       run_n 1 (eval_cell_co s r) = Some (Some n) /\
       spec_value s r = Some n).
Proof.
  intros s r. split.
  - intro H. apply cofix_corresponds_empty. exact H.
  - intros n H. apply cofix_corresponds_lit. exact H.
Qed.

(* An error under an operand reaches the enclosing IFERROR in both. *)
Theorem cofix_spec_correspondence_nested_iferror :
  forall s r,
    get_cell s r =
      CForm (EIfErr (EAdd (EInt 1%Z) (EDiv (EInt 1%Z) (EInt 0%Z)))
                    (EInt 99%Z)) ->
    spec_value s r = Some 99%Z /\
    run_n 100 (eval_cell_co s r) = Some (Some 99%Z).
Proof.
  intros s r Hform. split.
  - unfold spec_value, eval_cell. rewrite Hform. reflexivity.
  - unfold eval_cell_co. rewrite Hform. reflexivity.
Qed.
