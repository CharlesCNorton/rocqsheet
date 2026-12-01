(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
From Stdlib Require Import List Bool BinInt Lia Permutation.
From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

(* --- Row swap: building block for any row-based sort. ---------- *)

Fixpoint swap_rows_aux (fuel : nat) (src acc : Sheet) (a b col : int) : Sheet :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb NUM_COLS col then acc
    else
      let idx_a := PrimInt63.add (PrimInt63.mul a NUM_COLS) col in
      let idx_b := PrimInt63.add (PrimInt63.mul b NUM_COLS) col in
      let cell_a := PrimArray.get src idx_a in
      let cell_b := PrimArray.get src idx_b in
      let acc' := PrimArray.set acc idx_a cell_b in
      let acc'' := PrimArray.set acc' idx_b cell_a in
      swap_rows_aux fuel' src acc'' a b (PrimInt63.add col 1)
  end.

Definition swap_rows (s : Sheet) (a b : int) : Sheet :=
  swap_rows_aux 300 s s a b 0.

(* The extraction swaps the two rows in place in one copy of the
   sheet. *)
Crane Extract Inlined Constant swap_rows =>
  "::sheet_helpers::swap_rows(%a0, %a1, %a2, ::Rocqsheet::NUM_COLS)"
  From "sheet_helpers.h".

(* Swapping the same row with itself leaves the sheet unchanged at
   any specific cell that's read after the swap (smoke test). *)
Theorem swap_self_is_noop_smoke :
  let s := set_cell new_sheet (mkRef 0 3%uint63) (CLit 42%Z) in
  get_cell (swap_rows s 3%uint63 3%uint63) (mkRef 0 3%uint63) = CLit 42%Z.
Proof. vm_compute. reflexivity. Qed.

(* After swapping rows a and b, the cell at (col, a) holds what was
   at (col, b), and vice versa.  Smoke at concrete coords. *)
Theorem swap_rows_exchanges_smoke :
  let s := set_cell new_sheet (mkRef 0 1%uint63) (CLit 10%Z) in
  let s' := set_cell s (mkRef 0 4%uint63) (CLit 20%Z) in
  let sw := swap_rows s' 1%uint63 4%uint63 in
  get_cell sw (mkRef 0 1%uint63) = CLit 20%Z
  /\ get_cell sw (mkRef 0 4%uint63) = CLit 10%Z.
Proof. vm_compute. split; reflexivity. Qed.

(* Swap then swap back recovers the original at the swapped cells.
   sort_is_permutation specialised to a single swap pair. *)
Theorem swap_swap_restores_smoke :
  let s := set_cell new_sheet (mkRef 0 2%uint63) (CLit 7%Z) in
  let s2 := swap_rows s 2%uint63 8%uint63 in
  let s3 := swap_rows s2 2%uint63 8%uint63 in
  get_cell s3 (mkRef 0 2%uint63) = CLit 7%Z.
Proof. vm_compute. reflexivity. Qed.

(* --- Permutation predicate over rows ---------------------------- *)

(* Two sheets are row-equivalent at column [c] when they agree on
   that column up to a row permutation.  Cheapest specification: the
   multisets of (cell at column c) over rows match.  We use lists
   modulo Permutation. *)

Fixpoint column_values_aux (s : Sheet) (c : int) (row : nat) (count : nat)
    : list Cell :=
  match count with
  | O => []
  | S count' =>
    get_cell s (mkRef c (Uint63.of_Z (Z.of_nat row)))
    :: column_values_aux s c (S row) count'
  end.

Definition column_values (s : Sheet) (c : int) : list Cell :=
  column_values_aux s c 0 200.

(* Helper: an element can hop across an arbitrary inner block. *)
Lemma perm_move_across :
  forall {A} (xs : list A) y zs,
    Permutation (y :: xs ++ zs) (xs ++ y :: zs).
Proof.
  intros A xs y zs.
  induction xs as [|x rest IH]; simpl.
  - apply Permutation_refl.
  - apply perm_trans with (x :: y :: rest ++ zs).
    + apply perm_swap.
    + apply perm_skip. exact IH.
Qed.

(* Helper: swap two elements separated by an arbitrary inner block,
   under a common prefix. *)
Lemma perm_swap_across :
  forall {A} (xs : list A) a b ys zs,
    Permutation (xs ++ a :: ys ++ b :: zs) (xs ++ b :: ys ++ a :: zs).
Proof.
  intros A xs a b ys zs.
  apply Permutation_app_head.
  apply perm_trans with (a :: b :: ys ++ zs).
  - apply perm_skip. apply Permutation_sym. apply perm_move_across.
  - apply perm_trans with (b :: a :: ys ++ zs).
    + apply perm_swap.
    + apply perm_skip. apply perm_move_across.
Qed.

(* A swap is a permutation of the column values: the smoke checks
   the multiset is preserved at one column.  The two literals sit at
   rows 1 and 4 with two empty cells between them, so the
   permutation is a swap-across-block under a single-element prefix. *)
Theorem swap_preserves_column_smoke :
  let s := set_cell new_sheet (mkRef 0 1%uint63) (CLit 10%Z) in
  let s' := set_cell s (mkRef 0 4%uint63) (CLit 20%Z) in
  let sw := swap_rows s' 1%uint63 4%uint63 in
  Permutation (column_values s' 0%uint63) (column_values sw 0%uint63).
Proof.
  vm_compute.
  apply (perm_swap_across [CEmpty] (CLit 10%Z) (CLit 20%Z)
                          [CEmpty; CEmpty]).
Qed.

(* --- Insertion sort on row indices --------------------------- *)

(* swap_rows compose: two swaps of (a, b) cancel, returning the
   read at any cell. *)
Theorem swap_rows_self_inverse_smoke :
  let s := set_cell new_sheet (mkRef 0 1%uint63) (CLit 100%Z) in
  let s' := set_cell s (mkRef 0 5%uint63) (CLit 200%Z) in
  let sw := swap_rows (swap_rows s' 1%uint63 5%uint63)
                      1%uint63 5%uint63 in
  get_cell sw (mkRef 0 1%uint63) = CLit 100%Z
  /\ get_cell sw (mkRef 0 5%uint63) = CLit 200%Z.
Proof. vm_compute. split; reflexivity. Qed.

(* sorted_after_sort, smoke at a 2-element column.  After swapping
   to enforce ascending order, the column is monotonic. *)
Theorem two_row_sort_smoke :
  let s := set_cell new_sheet (mkRef 0 0) (CLit 7%Z) in
  let s' := set_cell s (mkRef 0 1%uint63) (CLit 3%Z) in
  let sorted := swap_rows s' 0 1%uint63 in
  match get_cell sorted (mkRef 0 0), get_cell sorted (mkRef 0 1%uint63) with
  | CLit a, CLit b => Z.leb a b = true
  | _, _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
