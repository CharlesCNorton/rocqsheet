(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Inserting and then deleting the same row or column gives back the
   cells it moved and the references that pointed at them. *)

From Stdlib Require Import List BinInt.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet Shift.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Theorem delete_after_insert_row_restores_smoke :
  let s := set_cell (set_cell new_sheet (mkRef 0 3%uint63) (CLit 5%Z))
                    (mkRef 2%uint63 9%uint63) (CLit 6%Z) in
  let s' := delete_row (insert_row s 4%uint63) 4%uint63 in
  get_cell s' (mkRef 0 3%uint63) = CLit 5%Z
  /\ get_cell s' (mkRef 2%uint63 9%uint63) = CLit 6%Z
  /\ get_cell s' (mkRef 2%uint63 10%uint63) = CEmpty.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem delete_after_insert_col_restores_smoke :
  let s := set_cell (set_cell new_sheet (mkRef 1%uint63 0) (CLit 5%Z))
                    (mkRef 7%uint63 2%uint63) (CLit 6%Z) in
  let s' := delete_col (insert_col s 3%uint63) 3%uint63 in
  get_cell s' (mkRef 1%uint63 0) = CLit 5%Z
  /\ get_cell s' (mkRef 7%uint63 2%uint63) = CLit 6%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem insert_after_delete_recovers_smoke :
  let s := set_cell new_sheet (mkRef 0 7%uint63) (CLit 99%Z) in
  let s' := insert_row (delete_row s 5%uint63) 5%uint63 in
  get_cell s' (mkRef 0 7%uint63) = CLit 99%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem ref_insert_then_delete_restores_smoke :
  let r := mkRef 4%uint63 12%uint63 in
  match ge_map_ref (mkGridEdit true true 3%uint63) r with
  | Some r' => ge_map_ref (mkGridEdit true false 3%uint63) r' = Some r
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem range_insert_then_delete_restores_smoke :
  let tl := mkRef 0 2%uint63 in
  let br := mkRef 3%uint63 8%uint63 in
  match ge_map_range (mkGridEdit false true 1%uint63) tl br with
  | Some (tl', br') =>
    ge_map_range (mkGridEdit false false 1%uint63) tl' br' = Some (tl, br)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.
