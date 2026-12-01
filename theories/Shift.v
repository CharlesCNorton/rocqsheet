(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
From Stdlib Require Import List BinInt Lia.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Corelib Require Import PrimInt63 Uint63Axioms.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Definition shift_ref (dc dr : int) (r : CellRef) : CellRef :=
  mkRef (PrimInt63.add (ref_col r) dc) (PrimInt63.add (ref_row r) dr).

Fixpoint shift_refs (dc dr : int) (e : Expr) : Expr :=
  match e with
  | EInt n => EInt n
  | ERef r => ERef (shift_ref dc dr r)
  | EAdd a b => EAdd (shift_refs dc dr a) (shift_refs dc dr b)
  | ESub a b => ESub (shift_refs dc dr a) (shift_refs dc dr b)
  | EMul a b => EMul (shift_refs dc dr a) (shift_refs dc dr b)
  | EDiv a b => EDiv (shift_refs dc dr a) (shift_refs dc dr b)
  | EEq a b => EEq (shift_refs dc dr a) (shift_refs dc dr b)
  | ELt a b => ELt (shift_refs dc dr a) (shift_refs dc dr b)
  | EGt a b => EGt (shift_refs dc dr a) (shift_refs dc dr b)
  | EIf c t e => EIf (shift_refs dc dr c) (shift_refs dc dr t) (shift_refs dc dr e)
  | EMod a b => EMod (shift_refs dc dr a) (shift_refs dc dr b)
  | EPow a b => EPow (shift_refs dc dr a) (shift_refs dc dr b)
  | ENot a => ENot (shift_refs dc dr a)
  | EAnd a b => EAnd (shift_refs dc dr a) (shift_refs dc dr b)
  | EOr a b => EOr (shift_refs dc dr a) (shift_refs dc dr b)
  | ESum tl br => ESum (shift_ref dc dr tl) (shift_ref dc dr br)
  | EAvg tl br => EAvg (shift_ref dc dr tl) (shift_ref dc dr br)
  | ECount tl br => ECount (shift_ref dc dr tl) (shift_ref dc dr br)
  | EIfErr a fb => EIfErr (shift_refs dc dr a) (shift_refs dc dr fb)
  | EFloat f => EFloat f
  | EFAdd a b => EFAdd (shift_refs dc dr a) (shift_refs dc dr b)
  | EFSub a b => EFSub (shift_refs dc dr a) (shift_refs dc dr b)
  | EFMul a b => EFMul (shift_refs dc dr a) (shift_refs dc dr b)
  | EFDiv a b => EFDiv (shift_refs dc dr a) (shift_refs dc dr b)
  | EStr s => EStr s
  | EConcat a b => EConcat (shift_refs dc dr a) (shift_refs dc dr b)
  | ELen a => ELen (shift_refs dc dr a)
  | ESubstr a b c => ESubstr (shift_refs dc dr a) (shift_refs dc dr b) (shift_refs dc dr c)
  | EBool b => EBool b
  | EBNot a => EBNot (shift_refs dc dr a)
  | EBAnd a b => EBAnd (shift_refs dc dr a) (shift_refs dc dr b)
  | EBOr a b => EBOr (shift_refs dc dr a) (shift_refs dc dr b)
  | EMin tl br => EMin (shift_ref dc dr tl) (shift_ref dc dr br)
  | EMax tl br => EMax (shift_ref dc dr tl) (shift_ref dc dr br)
  | ECountN tl br => ECountN (shift_ref dc dr tl) (shift_ref dc dr br)
  | ECountA tl br => ECountA (shift_ref dc dr tl) (shift_ref dc dr br)
  | ESumIf tl br op lit sumtl =>
    ESumIf (shift_ref dc dr tl) (shift_ref dc dr br) op lit
           (shift_ref dc dr sumtl)
  | ECountIf tl br op lit =>
    ECountIf (shift_ref dc dr tl) (shift_ref dc dr br) op lit
  | EAvgIf tl br op lit sumtl =>
    EAvgIf (shift_ref dc dr tl) (shift_ref dc dr br) op lit
           (shift_ref dc dr sumtl)
  | EVarSamp tl br => EVarSamp (shift_ref dc dr tl) (shift_ref dc dr br)
  | EVarPop tl br => EVarPop (shift_ref dc dr tl) (shift_ref dc dr br)
  | EStdevSamp tl br =>
    EStdevSamp (shift_ref dc dr tl) (shift_ref dc dr br)
  | EStdevPop tl br =>
    EStdevPop (shift_ref dc dr tl) (shift_ref dc dr br)
  | EUpper a => EUpper (shift_refs dc dr a)
  | ELower a => ELower (shift_refs dc dr a)
  | ETrim a => ETrim (shift_refs dc dr a)
  | EFind a b => EFind (shift_refs dc dr a) (shift_refs dc dr b)
  | EReplaceS a b c d =>
    EReplaceS (shift_refs dc dr a) (shift_refs dc dr b)
              (shift_refs dc dr c) (shift_refs dc dr d)
  | EMedian tl br => EMedian (shift_ref dc dr tl) (shift_ref dc dr br)
  | EModeV tl br => EModeV (shift_ref dc dr tl) (shift_ref dc dr br)
  | ERank x tl br =>
    ERank (shift_refs dc dr x) (shift_ref dc dr tl) (shift_ref dc dr br)
  | EPercentile x tl br =>
    EPercentile (shift_refs dc dr x) (shift_ref dc dr tl)
                (shift_ref dc dr br)
  | ENpvZ x tl br =>
    ENpvZ (shift_refs dc dr x) (shift_ref dc dr tl) (shift_ref dc dr br)
  | EVLookup x tl br i =>
    EVLookup (shift_refs dc dr x) (shift_ref dc dr tl)
             (shift_ref dc dr br) (shift_refs dc dr i)
  | EHLookup x tl br i =>
    EHLookup (shift_refs dc dr x) (shift_ref dc dr tl)
             (shift_ref dc dr br) (shift_refs dc dr i)
  | EMatchV x tl br =>
    EMatchV (shift_refs dc dr x) (shift_ref dc dr tl)
            (shift_ref dc dr br)
  | EIndex tl br a b =>
    EIndex (shift_ref dc dr tl) (shift_ref dc dr br)
           (shift_refs dc dr a) (shift_refs dc dr b)
  | EDate3 a b c =>
    EDate3 (shift_refs dc dr a) (shift_refs dc dr b)
           (shift_refs dc dr c)
  | EWeekdayF a => EWeekdayF (shift_refs dc dr a)
  | EEdateF a b => EEdateF (shift_refs dc dr a) (shift_refs dc dr b)
  | EEomonthF a b =>
    EEomonthF (shift_refs dc dr a) (shift_refs dc dr b)
  | EDatedif a b c =>
    EDatedif (shift_refs dc dr a) (shift_refs dc dr b)
             (shift_refs dc dr c)
  | EVLookupA x tl br i =>
    EVLookupA (shift_refs dc dr x) (shift_ref dc dr tl)
              (shift_ref dc dr br) (shift_refs dc dr i)
  | EHLookupA x tl br i =>
    EHLookupA (shift_refs dc dr x) (shift_ref dc dr tl)
              (shift_ref dc dr br) (shift_refs dc dr i)
  | EMatchA x tl br =>
    EMatchA (shift_refs dc dr x) (shift_ref dc dr tl)
            (shift_ref dc dr br)
  | ETodayF => ETodayF
  | ENowF => ENowF
  | ERand => ERand
  | ERandK k lo hi =>
    ERandK k (shift_refs dc dr lo) (shift_refs dc dr hi)
  | EToInt a => EToInt (shift_refs dc dr a)
  | EToFloat a => EToFloat (shift_refs dc dr a)
  | EToStr a => EToStr (shift_refs dc dr a)
  | EToBool a => EToBool (shift_refs dc dr a)
  | EToDate a => EToDate (shift_refs dc dr a)
  | ETvm k a b c d e =>
    ETvm k (shift_refs dc dr a) (shift_refs dc dr b) (shift_refs dc dr c)
      (shift_refs dc dr d) (shift_refs dc dr e)
  | EIrr g tl br =>
    EIrr (shift_refs dc dr g) (shift_ref dc dr tl) (shift_ref dc dr br)
  end.

(* [e] with [f] applied to every reference, each corner of a range
   separately. *)
Fixpoint map_refs (f : CellRef -> CellRef) (e : Expr) : Expr :=
  match e with
  | EInt n => EInt n
  | ERef r => ERef (f r)
  | EAdd a b => EAdd (map_refs f a) (map_refs f b)
  | ESub a b => ESub (map_refs f a) (map_refs f b)
  | EMul a b => EMul (map_refs f a) (map_refs f b)
  | EDiv a b => EDiv (map_refs f a) (map_refs f b)
  | EEq a b => EEq (map_refs f a) (map_refs f b)
  | ELt a b => ELt (map_refs f a) (map_refs f b)
  | EGt a b => EGt (map_refs f a) (map_refs f b)
  | EIf c t e => EIf (map_refs f c) (map_refs f t) (map_refs f e)
  | EMod a b => EMod (map_refs f a) (map_refs f b)
  | EPow a b => EPow (map_refs f a) (map_refs f b)
  | ENot a => ENot (map_refs f a)
  | EAnd a b => EAnd (map_refs f a) (map_refs f b)
  | EOr a b => EOr (map_refs f a) (map_refs f b)
  | ESum tl br => ESum (f tl) (f br)
  | EAvg tl br => EAvg (f tl) (f br)
  | ECount tl br => ECount (f tl) (f br)
  | EIfErr a fb => EIfErr (map_refs f a) (map_refs f fb)
  | EFloat x => EFloat x
  | EFAdd a b => EFAdd (map_refs f a) (map_refs f b)
  | EFSub a b => EFSub (map_refs f a) (map_refs f b)
  | EFMul a b => EFMul (map_refs f a) (map_refs f b)
  | EFDiv a b => EFDiv (map_refs f a) (map_refs f b)
  | EStr s => EStr s
  | EConcat a b => EConcat (map_refs f a) (map_refs f b)
  | ELen a => ELen (map_refs f a)
  | ESubstr a b c => ESubstr (map_refs f a) (map_refs f b) (map_refs f c)
  | EBool b => EBool b
  | EBNot a => EBNot (map_refs f a)
  | EBAnd a b => EBAnd (map_refs f a) (map_refs f b)
  | EBOr a b => EBOr (map_refs f a) (map_refs f b)
  | EMin tl br => EMin (f tl) (f br)
  | EMax tl br => EMax (f tl) (f br)
  | ECountN tl br => ECountN (f tl) (f br)
  | ECountA tl br => ECountA (f tl) (f br)
  | ESumIf tl br op lit sumtl => ESumIf (f tl) (f br) op lit (f sumtl)
  | ECountIf tl br op lit => ECountIf (f tl) (f br) op lit
  | EAvgIf tl br op lit sumtl => EAvgIf (f tl) (f br) op lit (f sumtl)
  | EVarSamp tl br => EVarSamp (f tl) (f br)
  | EVarPop tl br => EVarPop (f tl) (f br)
  | EStdevSamp tl br => EStdevSamp (f tl) (f br)
  | EStdevPop tl br => EStdevPop (f tl) (f br)
  | EUpper a => EUpper (map_refs f a)
  | ELower a => ELower (map_refs f a)
  | ETrim a => ETrim (map_refs f a)
  | EFind a b => EFind (map_refs f a) (map_refs f b)
  | EReplaceS a b c d =>
    EReplaceS (map_refs f a) (map_refs f b) (map_refs f c) (map_refs f d)
  | EMedian tl br => EMedian (f tl) (f br)
  | EModeV tl br => EModeV (f tl) (f br)
  | ERank x tl br => ERank (map_refs f x) (f tl) (f br)
  | EPercentile x tl br => EPercentile (map_refs f x) (f tl) (f br)
  | ENpvZ x tl br => ENpvZ (map_refs f x) (f tl) (f br)
  | EVLookup x tl br i => EVLookup (map_refs f x) (f tl) (f br) (map_refs f i)
  | EHLookup x tl br i => EHLookup (map_refs f x) (f tl) (f br) (map_refs f i)
  | EMatchV x tl br => EMatchV (map_refs f x) (f tl) (f br)
  | EIndex tl br a b => EIndex (f tl) (f br) (map_refs f a) (map_refs f b)
  | EDate3 a b c => EDate3 (map_refs f a) (map_refs f b) (map_refs f c)
  | EWeekdayF a => EWeekdayF (map_refs f a)
  | EEdateF a b => EEdateF (map_refs f a) (map_refs f b)
  | EEomonthF a b => EEomonthF (map_refs f a) (map_refs f b)
  | EDatedif a b c => EDatedif (map_refs f a) (map_refs f b) (map_refs f c)
  | EVLookupA x tl br i =>
    EVLookupA (map_refs f x) (f tl) (f br) (map_refs f i)
  | EHLookupA x tl br i =>
    EHLookupA (map_refs f x) (f tl) (f br) (map_refs f i)
  | EMatchA x tl br => EMatchA (map_refs f x) (f tl) (f br)
  | ETodayF => ETodayF
  | ENowF => ENowF
  | ERand => ERand
  | ERandK k lo hi => ERandK k (map_refs f lo) (map_refs f hi)
  | EToInt a => EToInt (map_refs f a)
  | EToFloat a => EToFloat (map_refs f a)
  | EToStr a => EToStr (map_refs f a)
  | EToBool a => EToBool (map_refs f a)
  | EToDate a => EToDate (map_refs f a)
  | ETvm k a b c d e =>
    ETvm k (map_refs f a) (map_refs f b) (map_refs f c) (map_refs f d)
      (map_refs f e)
  | EIrr g tl br => EIrr (map_refs f g) (f tl) (f br)
  end.

(* [r] moved [dc] columns and [dr] rows, where an offset below zero is
   the int63 that wraps to it; a reference the move takes off the grid
   becomes #REF!, and an invalid reference stays as it is.  The
   coordinates come from [cell_col_of] and [cell_row_of], since the
   extraction qualifies the [CellRef] projections with the kernel's
   module name, which C++ reads as a base class. *)
Definition offset_ref (dc dr : int) (r : CellRef) : CellRef :=
  if negb (valid_ref r) then r
  else
    let r' := mkRef (PrimInt63.add (cell_col_of r) dc)
                    (PrimInt63.add (cell_row_of r) dr) in
    if valid_ref r' then r' else ref_invalid.

(* A formula copied [dc] columns and [dr] rows away: its references
   move with it. *)
Definition offset_refs (dc dr : int) (e : Expr) : Expr :=
  map_refs (offset_ref dc dr) e.

Theorem offset_refs_moves_smoke :
  offset_refs 0 2 (EAdd (ERef (mkRef 1 3)) (ESum (mkRef 0 0) (mkRef 0 4)))
  = EAdd (ERef (mkRef 1 5)) (ESum (mkRef 0 2) (mkRef 0 6)).
Proof. vm_compute. reflexivity. Qed.

Theorem offset_refs_off_grid_is_ref_invalid_smoke :
  offset_refs 0 (PrimInt63.sub 0 3) (ERef (mkRef 1 1)) = ERef ref_invalid.
Proof. vm_compute. reflexivity. Qed.

Theorem shift_ref_zero : forall r, shift_ref 0 0 r = r.
Proof.
  intros [c rw]. unfold shift_ref. simpl.
  assert (PrimInt63.add c 0 = c) as Hc.
  { apply to_Z_inj.
    rewrite add_spec.
    pose proof (to_Z_bounded c).
    assert (Uint63Axioms.to_Z 0 = 0%Z) by reflexivity.
    rewrite H0. rewrite Z.add_0_r.
    rewrite Z.mod_small; lia. }
  assert (PrimInt63.add rw 0 = rw) as Hr.
  { apply to_Z_inj.
    rewrite add_spec.
    pose proof (to_Z_bounded rw).
    assert (Uint63Axioms.to_Z 0 = 0%Z) by reflexivity.
    rewrite H0. rewrite Z.add_0_r.
    rewrite Z.mod_small; lia. }
  rewrite Hc, Hr. reflexivity.
Qed.

Theorem shift_refs_zero : forall e, shift_refs 0 0 e = e.
Proof.
  induction e; simpl;
    try rewrite IHe1; try rewrite IHe2; try rewrite IHe3;
    try rewrite IHe4; try rewrite IHe5;
    try rewrite IHe;
    try rewrite !shift_ref_zero;
    reflexivity.
Qed.

(* paste_at_offset is just shift_refs — copy then paste at the same
   location is the identity, paste preserves cell types because the
   transformation is over Expr only. *)
Theorem paste_at_origin_is_identity : forall e, shift_refs 0 0 e = e.
Proof. exact shift_refs_zero. Qed.

(* Smoke: composing two shifts at concrete deltas equals one shift
   by the sum. *)
Theorem shift_ref_compose_smoke :
  shift_ref 1 2 (shift_ref 3 4 (mkRef 5 6))
  = shift_ref (PrimInt63.add 1 3) (PrimInt63.add 2 4) (mkRef 5 6).
Proof. vm_compute. reflexivity. Qed.

(* Smoke: shifting an Expr tree composes through the structure. *)
Theorem shift_refs_compose_smoke :
  let e := EAdd (ERef (mkRef 1 2)) (ERef (mkRef 3 4)) in
  shift_refs 1 1 (shift_refs 2 2 e)
  = shift_refs (PrimInt63.add 1 2) (PrimInt63.add 1 2) e.
Proof. vm_compute. reflexivity. Qed.

(* Inverse: shift by (dc, dr) and then by (-dc, -dr) restores the
   original ref, smoke at concrete deltas. *)
Theorem shift_ref_inverse_smoke :
  shift_ref (PrimInt63.sub 0 3) (PrimInt63.sub 0 4)
            (shift_ref 3 4 (mkRef 10 20))
  = mkRef 10 20.
Proof. vm_compute. reflexivity. Qed.

(* ----- Row and column edits -------------------------------------- *)
(* A grid edit inserts or deletes one row ([ge_rows] true) or one
   column at index [ge_at].  [ge_cell_at] says which cell each grid
   position holds afterwards; [ge_map_ref] and [ge_map_range] say where
   a reference or a rectangle lands, and [adjust_refs] rewrites a
   formula so that it keeps naming the cells it named before. *)

Record grid_edit : Type := mkGridEdit {
  ge_rows : bool;
  ge_insert : bool;
  ge_at : int
}.

(* The number of rows or columns along the edited axis. *)
Definition ge_limit (ge : grid_edit) : int :=
  if ge_rows ge then NUM_ROWS else NUM_COLS.

(* A reference's coordinate along the edited axis. *)
Definition ge_coord (ge : grid_edit) (r : CellRef) : int :=
  if ge_rows ge then cell_row_of r else cell_col_of r.

(* [r] with its coordinate along the edited axis replaced by [k]. *)
Definition ge_with (ge : grid_edit) (r : CellRef) (k : int) : CellRef :=
  if ge_rows ge then mkRef (cell_col_of r) k else mkRef k (cell_row_of r).

(* The grid index at coordinate [k] along the edited axis, in the
   column (row edit) or row (column edit) of index [idx]. *)
Definition ge_index_at (ge : grid_edit) (idx k : int) : int :=
  if ge_rows ge
  then PrimInt63.add (PrimInt63.mul k NUM_COLS) (PrimInt63.mod idx NUM_COLS)
  else PrimInt63.add (PrimInt63.mul (PrimInt63.div idx NUM_COLS) NUM_COLS) k.

(* The cell grid index [idx] holds after the edit.  Positions before
   the edit keep their cell; an insert empties the inserted row or
   column and moves the rest one step on, dropping the last; a delete
   moves the rest one step back and empties the last. *)
Definition ge_cell_at (ge : grid_edit) (src : Sheet) (idx : int) : Cell :=
  let k := if ge_rows ge then PrimInt63.div idx NUM_COLS
           else PrimInt63.mod idx NUM_COLS in
  let p := ge_at ge in
  if PrimInt63.ltb k p then PrimArray.get src idx
  else if ge_insert ge then
    if PrimInt63.eqb k p then CEmpty
    else PrimArray.get src (ge_index_at ge idx (PrimInt63.sub k 1))
  else if PrimInt63.eqb k (PrimInt63.sub (ge_limit ge) 1) then CEmpty
  else PrimArray.get src (ge_index_at ge idx (PrimInt63.add k 1)).

Fixpoint ge_sheet_aux (ge : grid_edit) (src acc : Sheet) (idx : int)
    (fuel : nat) : Sheet :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE idx then acc
    else ge_sheet_aux ge src (PrimArray.set acc idx (ge_cell_at ge src idx))
           (PrimInt63.add idx 1) fuel'
  end.

(* The sheet's cells moved by the edit.  The result is built in a copy,
   so [s] is only read.  The extraction fills one array in a loop. *)
Definition ge_apply_sheet (ge : grid_edit) (s : Sheet) : Sheet :=
  ge_sheet_aux ge s (PrimArray.copy s) 0 60000.

Crane Extract Inlined Constant ge_apply_sheet =>
  "::sheet_helpers::tabulate(::Rocqsheet::GRID_SIZE, %a1, %a0, [](const auto& _src, const auto& _ge, int64_t _i) { return ::Shift::ge_cell_at(_ge, _src, _i); })"
  From "sheet_helpers.h".

(* Where reference [r] points after the edit: [None] when the edit
   deletes its row or column, or an insert pushes it off the grid.  A
   reference outside the grid stays as it is. *)
Definition ge_map_ref (ge : grid_edit) (r : CellRef) : option CellRef :=
  if negb (valid_ref r) then Some r
  else
    let k := ge_coord ge r in
    let p := ge_at ge in
    if PrimInt63.ltb k p then Some r
    else if ge_insert ge then
      let k' := PrimInt63.add k 1 in
      if PrimInt63.ltb k' (ge_limit ge) then Some (ge_with ge r k') else None
    else if PrimInt63.eqb k p then None
    else Some (ge_with ge r (PrimInt63.sub k 1)).

(* [k + 1], held at [last].  A top-level function, so the extraction
   gives it a declared [int64_t] result: as a local function its two
   branches deduce different integer types. *)
Definition ge_bump (last k : int) : int :=
  if PrimInt63.ltb k last then PrimInt63.add k 1 else last.

(* Where rectangle [tl:br] lies after the edit.  An insert before it
   moves it and an insert inside it widens it; a delete before it moves
   it and a delete inside it narrows it.  Whatever an insert pushes off
   the grid is cut away.  [None] when the edit deletes or pushes off
   every row or column of the rectangle.  The corners keep their order
   along the axis, so a rectangle written bottom-up stays bottom-up. *)
Definition ge_map_range (ge : grid_edit) (tl br : CellRef)
    : option (CellRef * CellRef) :=
  if negb (andb (valid_ref tl) (valid_ref br)) then Some (tl, br)
  else
    let a := ge_coord ge tl in
    let b := ge_coord ge br in
    let up := PrimInt63.leb a b in
    let lo := if up then a else b in
    let hi := if up then b else a in
    let p := ge_at ge in
    let last := PrimInt63.sub (ge_limit ge) 1 in
    let span :=
      if PrimInt63.ltb hi p then Some (lo, hi)
      else if ge_insert ge then
        if PrimInt63.leb p lo then
          (if PrimInt63.ltb lo last then
             Some (PrimInt63.add lo 1, ge_bump last hi)
           else None)
        else Some (lo, ge_bump last hi)
      else if PrimInt63.ltb p lo then
        Some (PrimInt63.sub lo 1, PrimInt63.sub hi 1)
      else if PrimInt63.eqb lo hi then None
      else Some (lo, PrimInt63.sub hi 1) in
    match span with
    | None => None
    | Some (lo', hi') =>
      if up then Some (ge_with ge tl lo', ge_with ge br hi')
      else Some (ge_with ge tl hi', ge_with ge br lo')
    end.

Definition ge_ref_expr (ge : grid_edit) (r : CellRef) : Expr :=
  match ge_map_ref ge r with
  | Some r' => ERef r'
  | None => ERef ref_invalid
  end.

(* A rectangle's constructor rebuilt over the moved rectangle, or the
   #REF! reference when the rectangle is gone. *)
Definition ge_range_expr (ge : grid_edit) (tl br : CellRef)
    (k : CellRef -> CellRef -> Expr) : Expr :=
  match ge_map_range ge tl br with
  | Some (tl', br') => k tl' br'
  | None => ERef ref_invalid
  end.

(* SUMIF and AVERAGEIF also carry the corner of the summed rectangle. *)
Definition ge_range_anchor_expr (ge : grid_edit) (tl br sumtl : CellRef)
    (k : CellRef -> CellRef -> CellRef -> Expr) : Expr :=
  match ge_map_range ge tl br, ge_map_ref ge sumtl with
  | Some (tl', br'), Some st' => k tl' br' st'
  | _, _ => ERef ref_invalid
  end.

(* The formula after the edit: every reference and rectangle moved
   with the cells it names, and every one whose cells the edit deletes
   replaced by #REF!. *)
Fixpoint adjust_refs (ge : grid_edit) (e : Expr) : Expr :=
  match e with
  | EInt n => EInt n
  | ERef r => ge_ref_expr ge r
  | EAdd a b => EAdd (adjust_refs ge a) (adjust_refs ge b)
  | ESub a b => ESub (adjust_refs ge a) (adjust_refs ge b)
  | EMul a b => EMul (adjust_refs ge a) (adjust_refs ge b)
  | EDiv a b => EDiv (adjust_refs ge a) (adjust_refs ge b)
  | EEq a b => EEq (adjust_refs ge a) (adjust_refs ge b)
  | ELt a b => ELt (adjust_refs ge a) (adjust_refs ge b)
  | EGt a b => EGt (adjust_refs ge a) (adjust_refs ge b)
  | EIf c t f => EIf (adjust_refs ge c) (adjust_refs ge t) (adjust_refs ge f)
  | EMod a b => EMod (adjust_refs ge a) (adjust_refs ge b)
  | EPow a b => EPow (adjust_refs ge a) (adjust_refs ge b)
  | ENot a => ENot (adjust_refs ge a)
  | EAnd a b => EAnd (adjust_refs ge a) (adjust_refs ge b)
  | EOr a b => EOr (adjust_refs ge a) (adjust_refs ge b)
  | ESum tl br => ge_range_expr ge tl br (fun a b => ESum a b)
  | EAvg tl br => ge_range_expr ge tl br (fun a b => EAvg a b)
  | ECount tl br => ge_range_expr ge tl br (fun a b => ECount a b)
  | EIfErr a fb => EIfErr (adjust_refs ge a) (adjust_refs ge fb)
  | EFloat f => EFloat f
  | EFAdd a b => EFAdd (adjust_refs ge a) (adjust_refs ge b)
  | EFSub a b => EFSub (adjust_refs ge a) (adjust_refs ge b)
  | EFMul a b => EFMul (adjust_refs ge a) (adjust_refs ge b)
  | EFDiv a b => EFDiv (adjust_refs ge a) (adjust_refs ge b)
  | EStr s => EStr s
  | EConcat a b => EConcat (adjust_refs ge a) (adjust_refs ge b)
  | ELen a => ELen (adjust_refs ge a)
  | ESubstr a b c =>
    ESubstr (adjust_refs ge a) (adjust_refs ge b) (adjust_refs ge c)
  | EBool b => EBool b
  | EBNot a => EBNot (adjust_refs ge a)
  | EBAnd a b => EBAnd (adjust_refs ge a) (adjust_refs ge b)
  | EBOr a b => EBOr (adjust_refs ge a) (adjust_refs ge b)
  | EMin tl br => ge_range_expr ge tl br (fun a b => EMin a b)
  | EMax tl br => ge_range_expr ge tl br (fun a b => EMax a b)
  | ECountN tl br => ge_range_expr ge tl br (fun a b => ECountN a b)
  | ECountA tl br => ge_range_expr ge tl br (fun a b => ECountA a b)
  | ESumIf tl br op lit sumtl =>
    ge_range_anchor_expr ge tl br sumtl
      (fun tl' br' st' => ESumIf tl' br' op lit st')
  | ECountIf tl br op lit =>
    ge_range_expr ge tl br (fun tl' br' => ECountIf tl' br' op lit)
  | EAvgIf tl br op lit sumtl =>
    ge_range_anchor_expr ge tl br sumtl
      (fun tl' br' st' => EAvgIf tl' br' op lit st')
  | EVarSamp tl br => ge_range_expr ge tl br (fun a b => EVarSamp a b)
  | EVarPop tl br => ge_range_expr ge tl br (fun a b => EVarPop a b)
  | EStdevSamp tl br => ge_range_expr ge tl br (fun a b => EStdevSamp a b)
  | EStdevPop tl br => ge_range_expr ge tl br (fun a b => EStdevPop a b)
  | EUpper a => EUpper (adjust_refs ge a)
  | ELower a => ELower (adjust_refs ge a)
  | ETrim a => ETrim (adjust_refs ge a)
  | EFind a b => EFind (adjust_refs ge a) (adjust_refs ge b)
  | EReplaceS a b c d =>
    EReplaceS (adjust_refs ge a) (adjust_refs ge b)
              (adjust_refs ge c) (adjust_refs ge d)
  | EMedian tl br => ge_range_expr ge tl br (fun a b => EMedian a b)
  | EModeV tl br => ge_range_expr ge tl br (fun a b => EModeV a b)
  | ERank x tl br =>
    let x' := adjust_refs ge x in
    ge_range_expr ge tl br (fun tl' br' => ERank x' tl' br')
  | EPercentile x tl br =>
    let x' := adjust_refs ge x in
    ge_range_expr ge tl br (fun tl' br' => EPercentile x' tl' br')
  | ENpvZ x tl br =>
    let x' := adjust_refs ge x in
    ge_range_expr ge tl br (fun tl' br' => ENpvZ x' tl' br')
  | EVLookup x tl br i =>
    let x' := adjust_refs ge x in
    let i' := adjust_refs ge i in
    ge_range_expr ge tl br (fun tl' br' => EVLookup x' tl' br' i')
  | EHLookup x tl br i =>
    let x' := adjust_refs ge x in
    let i' := adjust_refs ge i in
    ge_range_expr ge tl br (fun tl' br' => EHLookup x' tl' br' i')
  | EMatchV x tl br =>
    let x' := adjust_refs ge x in
    ge_range_expr ge tl br (fun tl' br' => EMatchV x' tl' br')
  | EIndex tl br a b =>
    let a' := adjust_refs ge a in
    let b' := adjust_refs ge b in
    ge_range_expr ge tl br (fun tl' br' => EIndex tl' br' a' b')
  | EDate3 a b c =>
    EDate3 (adjust_refs ge a) (adjust_refs ge b) (adjust_refs ge c)
  | EWeekdayF a => EWeekdayF (adjust_refs ge a)
  | EEdateF a b => EEdateF (adjust_refs ge a) (adjust_refs ge b)
  | EEomonthF a b => EEomonthF (adjust_refs ge a) (adjust_refs ge b)
  | EDatedif a b c =>
    EDatedif (adjust_refs ge a) (adjust_refs ge b) (adjust_refs ge c)
  | EVLookupA x tl br i =>
    let x' := adjust_refs ge x in
    let i' := adjust_refs ge i in
    ge_range_expr ge tl br (fun tl' br' => EVLookupA x' tl' br' i')
  | EHLookupA x tl br i =>
    let x' := adjust_refs ge x in
    let i' := adjust_refs ge i in
    ge_range_expr ge tl br (fun tl' br' => EHLookupA x' tl' br' i')
  | EMatchA x tl br =>
    let x' := adjust_refs ge x in
    ge_range_expr ge tl br (fun tl' br' => EMatchA x' tl' br')
  | ETodayF => ETodayF
  | ENowF => ENowF
  | ERand => ERand
  | ERandK k lo hi => ERandK k (adjust_refs ge lo) (adjust_refs ge hi)
  | EToInt a => EToInt (adjust_refs ge a)
  | EToFloat a => EToFloat (adjust_refs ge a)
  | EToStr a => EToStr (adjust_refs ge a)
  | EToBool a => EToBool (adjust_refs ge a)
  | EToDate a => EToDate (adjust_refs ge a)
  | ETvm k a b c d e =>
    ETvm k (adjust_refs ge a) (adjust_refs ge b) (adjust_refs ge c)
      (adjust_refs ge d) (adjust_refs ge e)
  | EIrr g tl br =>
    let g' := adjust_refs ge g in
    ge_range_expr ge tl br (fun tl' br' => EIrr g' tl' br')
  end.

Fixpoint adjust_sheet_aux (ge : grid_edit) (s : Sheet) (idx : int)
    (fuel : nat) : Sheet :=
  match fuel with
  | O => s
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE idx then s
    else
      let s' :=
        match PrimArray.get s idx with
        | CForm e => PrimArray.set s idx (CForm (adjust_refs ge e))
        | _ => s
        end in
      adjust_sheet_aux ge s' (PrimInt63.add idx 1) fuel'
  end.

(* Every formula of the sheet passed through [adjust_refs]. *)
Definition adjust_sheet_refs (ge : grid_edit) (s : Sheet) : Sheet :=
  adjust_sheet_aux ge s 0 60000.

Crane Extract Inlined Constant adjust_sheet_refs =>
  "::find_replace_helpers::replace_in_sheet_impl(::Rocqsheet::GRID_SIZE, %a1, [&](const ::Rocqsheet::Expr& _e) { return ::Shift::adjust_refs(%a0, _e); })"
  From "find_replace_helpers.h".

(* The whole edit on a sheet: formulas adjusted, then cells moved. *)
Definition ge_edit_sheet (ge : grid_edit) (s : Sheet) : Sheet :=
  ge_apply_sheet ge (adjust_sheet_refs ge s).

(* --- Insert / delete row at the data level ----------------------- *)

Definition insert_row (s : Sheet) (r : int) : Sheet :=
  ge_apply_sheet (mkGridEdit true true r) s.

Definition delete_row (s : Sheet) (r : int) : Sheet :=
  ge_apply_sheet (mkGridEdit true false r) s.

Theorem insert_row_preserves_below_smoke :
  let s := set_cell new_sheet (mkRef 0 0) (CLit 42%Z) in
  get_cell (insert_row s 5%uint63) (mkRef 0 0) = CLit 42%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem insert_row_shifts_above_smoke :
  let s := set_cell new_sheet (mkRef 0 5%uint63) (CLit 7%Z) in
  get_cell (insert_row s 3%uint63) (mkRef 0 6%uint63) = CLit 7%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem insert_row_at_r_is_empty_smoke :
  let s := set_cell new_sheet (mkRef 1 5%uint63) (CLit 99%Z) in
  get_cell (insert_row s 5%uint63) (mkRef 1 5%uint63) = CEmpty.
Proof. vm_compute. reflexivity. Qed.

Theorem delete_row_drops_r_smoke :
  let s := set_cell new_sheet (mkRef 0 5%uint63) (CLit 13%Z) in
  let s' := set_cell s (mkRef 0 6%uint63) (CLit 17%Z) in
  get_cell (delete_row s' 5%uint63) (mkRef 0 5%uint63) = CLit 17%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem delete_row_preserves_below_smoke :
  let s := set_cell new_sheet (mkRef 0 2%uint63) (CLit 8%Z) in
  get_cell (delete_row s 5%uint63) (mkRef 0 2%uint63) = CLit 8%Z.
Proof. vm_compute. reflexivity. Qed.

(* --- Insert / delete column at the data level ------------------ *)
(* [insert_col s c] moves every cell at column c or right of it one
   column right, dropping the rightmost column, and empties column c.
   [delete_col] drops column c, moves the columns right of it one
   column left, and empties the rightmost column. *)

Definition insert_col (s : Sheet) (c : int) : Sheet :=
  ge_apply_sheet (mkGridEdit false true c) s.

Definition delete_col (s : Sheet) (c : int) : Sheet :=
  ge_apply_sheet (mkGridEdit false false c) s.

Theorem insert_col_shifts_right_smoke :
  let s := set_cell new_sheet (mkRef 5%uint63 0) (CLit 21%Z) in
  get_cell (insert_col s 3%uint63) (mkRef 6%uint63 0) = CLit 21%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem insert_col_at_c_is_empty_smoke :
  let s := set_cell new_sheet (mkRef 5%uint63 4%uint63) (CLit 99%Z) in
  get_cell (insert_col s 5%uint63) (mkRef 5%uint63 4%uint63) = CEmpty.
Proof. vm_compute. reflexivity. Qed.

Theorem delete_col_drops_c_smoke :
  let s := set_cell new_sheet (mkRef 5%uint63 0) (CLit 13%Z) in
  let s' := set_cell s (mkRef 6%uint63 0) (CLit 17%Z) in
  get_cell (delete_col s' 5%uint63) (mkRef 5%uint63 0) = CLit 17%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem delete_col_preserves_left_smoke :
  let s := set_cell new_sheet (mkRef 2%uint63 0) (CLit 8%Z) in
  get_cell (delete_col s 5%uint63) (mkRef 2%uint63 0) = CLit 8%Z.
Proof. vm_compute. reflexivity. Qed.

(* --- Reference movement ------------------------------------------ *)

(* A reference before the edited row or column does not move. *)
Theorem ge_map_ref_before : forall ge r,
  PrimInt63.ltb (ge_coord ge r) (ge_at ge) = true ->
  ge_map_ref ge r = Some r.
Proof.
  intros ge r H. unfold ge_map_ref. cbv zeta.
  destruct (negb (valid_ref r)); [reflexivity|].
  rewrite H. reflexivity.
Qed.

(* A reference outside the grid never moves. *)
Theorem ge_map_ref_invalid : forall ge, ge_map_ref ge ref_invalid = Some ref_invalid.
Proof.
  intros ge. unfold ge_map_ref. rewrite ref_invalid_not_valid. reflexivity.
Qed.

Theorem ge_map_ref_insert_row_smoke :
  ge_map_ref (mkGridEdit true true 2%uint63) (mkRef 0 5%uint63)
  = Some (mkRef 0 6%uint63).
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_ref_delete_row_hits_smoke :
  ge_map_ref (mkGridEdit true false 5%uint63) (mkRef 3%uint63 5%uint63) = None.
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_ref_insert_col_off_grid_smoke :
  ge_map_ref (mkGridEdit false true 0) (mkRef 259%uint63 0) = None.
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_range_insert_inside_widens_smoke :
  ge_map_range (mkGridEdit true true 3%uint63) (mkRef 0 0) (mkRef 0 4%uint63)
  = Some (mkRef 0 0, mkRef 0 5%uint63).
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_range_delete_inside_narrows_smoke :
  ge_map_range (mkGridEdit true false 0) (mkRef 1%uint63 0) (mkRef 2%uint63 4%uint63)
  = Some (mkRef 1%uint63 0, mkRef 2%uint63 3%uint63).
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_range_delete_only_column_smoke :
  ge_map_range (mkGridEdit false false 2%uint63)
    (mkRef 2%uint63 0) (mkRef 2%uint63 9%uint63) = None.
Proof. vm_compute. reflexivity. Qed.

Theorem ge_map_range_keeps_orientation_smoke :
  ge_map_range (mkGridEdit true true 0) (mkRef 0 4%uint63) (mkRef 0 1%uint63)
  = Some (mkRef 0 5%uint63, mkRef 0 2%uint63).
Proof. vm_compute. reflexivity. Qed.

(* A formula keeps its value when a row is inserted above the cell it
   reads: B1 = A3*2 reads A4 once A3's row moves down. *)
Theorem insert_row_keeps_formula_value :
  let s := set_cell (set_cell new_sheet (mkRef 0 2%uint63) (CLit 21%Z))
                    (mkRef 1%uint63 0)
                    (CForm (EMul (ERef (mkRef 0 2%uint63)) (EInt 2%Z))) in
  let s' := ge_edit_sheet (mkGridEdit true true 1%uint63) s in
  get_cell s' (mkRef 1%uint63 0)
    = CForm (EMul (ERef (mkRef 0 3%uint63)) (EInt 2%Z))
  /\ eval_cell DEFAULT_FUEL s' (mkRef 1%uint63 0) = EVal 42%Z.
Proof. vm_compute. split; reflexivity. Qed.

(* Deleting the row a formula reads turns the reference into #REF!. *)
Theorem delete_row_breaks_reference :
  let s := set_cell (set_cell new_sheet (mkRef 0 2%uint63) (CLit 21%Z))
                    (mkRef 1%uint63 0)
                    (CForm (EMul (ERef (mkRef 0 2%uint63)) (EInt 2%Z))) in
  let s' := ge_edit_sheet (mkGridEdit true false 2%uint63) s in
  get_cell s' (mkRef 1%uint63 0) = CForm (EMul (ERef ref_invalid) (EInt 2%Z))
  /\ eval_cell DEFAULT_FUEL s' (mkRef 1%uint63 0) = EErr.
Proof. vm_compute. split; reflexivity. Qed.

(* A sum keeps its value when a column is inserted inside its range. *)
Theorem insert_col_inside_sum_keeps_value :
  let s := set_cell (set_cell (set_cell new_sheet
             (mkRef 0 0) (CLit 4%Z)) (mkRef 1%uint63 0) (CLit 5%Z))
             (mkRef 0 1%uint63) (CForm (ESum (mkRef 0 0) (mkRef 1%uint63 0))) in
  let s' := ge_edit_sheet (mkGridEdit false true 1%uint63) s in
  get_cell s' (mkRef 0 1%uint63) = CForm (ESum (mkRef 0 0) (mkRef 2%uint63 0))
  /\ eval_cell DEFAULT_FUEL s' (mkRef 0 1%uint63) = EVal 9%Z.
Proof. vm_compute. split; reflexivity. Qed.
