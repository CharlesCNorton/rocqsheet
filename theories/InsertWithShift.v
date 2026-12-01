(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Formula references follow row and column edits.  [adjust_refs]
   rewrites every reference and rectangle of every constructor; these
   theorems check it through nested formulas, lookups and conditional
   aggregates. *)

From Stdlib Require Import List BinInt.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet Shift.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Definition a1 : CellRef := mkRef 0 0.
Definition a5 : CellRef := mkRef 0 4%uint63.
Definition b2 : CellRef := mkRef 1%uint63 1%uint63.
Definition c9 : CellRef := mkRef 2%uint63 8%uint63.

(* A reference at or below the inserted row moves down; one above it
   stays, through an IF and an IFERROR. *)
Theorem adjust_refs_nested_smoke :
  adjust_refs (mkGridEdit true true 2%uint63)
    (EIf (ERef a1) (EIfErr (ERef a5) (EInt 0%Z)) (ERef b2))
  = EIf (ERef a1) (EIfErr (ERef (mkRef 0 5%uint63)) (EInt 0%Z)) (ERef b2).
Proof. vm_compute. reflexivity. Qed.

(* A lookup's key and table both move with a column insert. *)
Theorem adjust_refs_vlookup_smoke :
  adjust_refs (mkGridEdit false true 1%uint63)
    (EVLookup (ERef b2) a1 c9 (EInt 2%Z))
  = EVLookup (ERef (mkRef 2%uint63 1%uint63)) a1 (mkRef 3%uint63 8%uint63)
             (EInt 2%Z).
Proof. vm_compute. reflexivity. Qed.

(* SUMIF's criteria rectangle narrows and its sum corner moves when a
   row inside the rectangle is deleted. *)
Theorem adjust_refs_sumif_smoke :
  adjust_refs (mkGridEdit true false 3%uint63)
    (ESumIf a1 a5 CmpGt 0%Z (mkRef 1%uint63 0))
  = ESumIf a1 (mkRef 0 3%uint63) CmpGt 0%Z (mkRef 1%uint63 0).
Proof. vm_compute. reflexivity. Qed.

(* Deleting the only column of a rectangle turns the aggregate into
   #REF!, which evaluates to an error. *)
Theorem adjust_refs_deleted_range_smoke :
  adjust_refs (mkGridEdit false false 0) (EAdd (ESum a1 a5) (EInt 1%Z))
  = EAdd (ERef ref_invalid) (EInt 1%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem deleted_range_evaluates_to_error :
  eval_expr DEFAULT_FUEL empty_visited new_sheet
    (adjust_refs (mkGridEdit false false 0) (ESum a1 a5)) = EErr.
Proof. vm_compute. reflexivity. Qed.

(* An edit that touches no reference leaves the formula as it was. *)
Theorem adjust_refs_far_edit_smoke :
  let e := EMul (ESum a1 c9) (ERef b2) in
  adjust_refs (mkGridEdit true true 100%uint63) e = e.
Proof. vm_compute. reflexivity. Qed.
