(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Goal Seek: the value of one cell that brings the formula in another
   cell to a goal.  The search widens a bracket around the changing
   cell's current value by doubling steps until the formula's distance
   from the goal changes sign, then halves the bracket: over integers
   first, for a value that reaches the goal exactly, then over floats,
   for one that comes within a billionth of it. *)

From Corelib Require Import PrimString PrimInt63 PrimFloat.
From Stdlib Require Import List BinInt Bool.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Parser.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
Import ListNotations.
Import Rocqsheet.

Local Open Scope pstring_scope.

Definition fl (n : int) : PrimFloat.float := PrimFloat.of_uint63 n.
Definition fzero : PrimFloat.float := fl 0.

Definition negative (x : PrimFloat.float) : bool := PrimFloat.ltb x fzero.

(* A result's number as a float. *)
Definition num_of (r : EvalResult) : option PrimFloat.float :=
  match r with
  | EVal z => Some (float_of_z z)
  | EFVal f => Some f
  | _ => None
  end.

(* How far [target] is from [goal] once [var] holds [c]; None when the
   target is not then a number. *)
Definition gap_with (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (c : Cell) : option PrimFloat.float :=
  match num_of (eval_cell DEFAULT_FUEL (set_cell s var c) target) with
  | Some v => Some (PrimFloat.sub v goal)
  | None => None
  end.

(* Whether the gap [b] is zero or lies on the other side of zero from
   the gap [a]. *)
Definition crosses (a : PrimFloat.float) (b : option PrimFloat.float) : bool :=
  match b with
  | Some gb =>
    orb (PrimFloat.eqb gb fzero) (negb (Bool.eqb (negative a) (negative gb)))
  | None => false
  end.

(* ----- Over integers ----------------------------------------------- *)

Definition gap_int (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (z : Z) : option PrimFloat.float :=
  gap_with s target var goal (CLit z).

(* A bracket of integers around [z0], whose gap is [g0], at which the
   gap changes sign: steps of [step], doubling, on either side, at most
   [k] of them. *)
Fixpoint widen_int (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (z0 : Z) (g0 : PrimFloat.float) (step : Z) (k : nat) : option (Z * Z) :=
  match k with
  | O => None
  | S k' =>
    if crosses g0 (gap_int s target var goal (Z.add z0 step))
    then Some (z0, Z.add z0 step)
    else if crosses g0 (gap_int s target var goal (Z.sub z0 step))
    then Some (Z.sub z0 step, z0)
    else widen_int s target var goal z0 g0 (Z.mul step 2) k'
  end.

(* The bracket [lo, hi] halved, at most [k] times, until its ends are
   adjacent or the middle reaches the goal; [lo_neg] is whether the gap
   at [lo] is negative. *)
Fixpoint bisect_int (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (lo hi : Z) (lo_neg : bool) (k : nat) : Z * Z :=
  match k with
  | O => (lo, hi)
  | S k' =>
    if Z.leb (Z.sub hi lo) 1 then (lo, hi)
    else
      let mid := Z.div (Z.add lo hi) 2 in
      match gap_int s target var goal mid with
      | None => (lo, hi)
      | Some gm =>
        if PrimFloat.eqb gm fzero then (mid, mid)
        else if Bool.eqb (negative gm) lo_neg
        then bisect_int s target var goal mid hi lo_neg k'
        else bisect_int s target var goal lo mid lo_neg k'
      end
  end.

Definition exact_at (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (z : Z) : bool :=
  match gap_int s target var goal z with
  | Some g => PrimFloat.eqb g fzero
  | None => false
  end.

Definition lo_negative (g : option PrimFloat.float) : bool :=
  match g with
  | Some x => negative x
  | None => false
  end.

(* An integer that brings [target] exactly to [goal], searched from
   [z0]. *)
Definition seek_int (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (z0 : Z) : option Z :=
  match gap_int s target var goal z0 with
  | None => None
  | Some g0 =>
    if PrimFloat.eqb g0 fzero then Some z0
    else
      match widen_int s target var goal z0 g0 1%Z 52 with
      | None => None
      | Some (lo, hi) =>
        let lo_neg := lo_negative (gap_int s target var goal lo) in
        let '(a, b) := bisect_int s target var goal lo hi lo_neg 128 in
        if exact_at s target var goal a then Some a
        else if exact_at s target var goal b then Some b
        else None
      end
  end.

(* ----- Over floats ------------------------------------------------- *)

Definition gap_float (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (x : PrimFloat.float) : option PrimFloat.float :=
  gap_with s target var goal (CFloat x).

Fixpoint widen_float (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (x0 g0 step : PrimFloat.float) (k : nat)
  : option (PrimFloat.float * PrimFloat.float) :=
  match k with
  | O => None
  | S k' =>
    let hi := PrimFloat.add x0 step in
    let lo := PrimFloat.sub x0 step in
    if crosses g0 (gap_float s target var goal hi) then Some (x0, hi)
    else if crosses g0 (gap_float s target var goal lo) then Some (lo, x0)
    else widen_float s target var goal x0 g0 (PrimFloat.mul step (fl 2)) k'
  end.

Fixpoint bisect_float (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (lo hi : PrimFloat.float) (lo_neg : bool) (k : nat) : PrimFloat.float :=
  let mid := PrimFloat.div (PrimFloat.add lo hi) (fl 2) in
  match k with
  | O => mid
  | S k' =>
    if orb (PrimFloat.eqb mid lo) (PrimFloat.eqb mid hi) then mid
    else
      match gap_float s target var goal mid with
      | None => mid
      | Some gm =>
        if PrimFloat.eqb gm fzero then mid
        else if Bool.eqb (negative gm) lo_neg
        then bisect_float s target var goal mid hi lo_neg k'
        else bisect_float s target var goal lo mid lo_neg k'
      end
  end.

(* Whether the gap [g] is within a billionth of the goal's size, or of
   1 for a goal smaller than 1. *)
Definition close (goal g : PrimFloat.float) : bool :=
  let size :=
    if PrimFloat.ltb (PrimFloat.abs goal) (fl 1) then fl 1
    else PrimFloat.abs goal in
  PrimFloat.leb (PrimFloat.abs g) (PrimFloat.div size (fl 1000000000)).

(* A float that brings [target] within a billionth of [goal], searched
   from [x0]. *)
Definition seek_float (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
    (x0 : PrimFloat.float) : option PrimFloat.float :=
  match gap_float s target var goal x0 with
  | None => None
  | Some g0 =>
    if PrimFloat.eqb g0 fzero then Some x0
    else
      match widen_float s target var goal x0 g0 (fl 1) 64 with
      | None => None
      | Some (lo, hi) =>
        let lo_neg := lo_negative (gap_float s target var goal lo) in
        let x := bisect_float s target var goal lo hi lo_neg 200 in
        match gap_float s target var goal x with
        | Some g => if close goal g then Some x else None
        | None => None
        end
      end
  end.

(* The value Goal Seek gives [var] to bring [target] to [goal]: an
   integer when one reaches the goal exactly, else a float within a
   billionth of it, searched from the cell's current value; None when
   neither is found. *)
Definition seek_cell (s : Sheet) (target var : CellRef) (goal : PrimFloat.float)
  : option Cell :=
  let z0 := match get_cell s var with CLit z => z | _ => 0%Z end in
  let x0 :=
    match get_cell s var with
    | CLit z => float_of_z z
    | CFloat f => f
    | _ => fzero
    end in
  match seek_int s target var goal z0 with
  | Some z => Some (CLit z)
  | None =>
    match seek_float s target var goal x0 with
    | Some x => Some (CFloat x)
    | None => None
    end
  end.

(* ----- The dialog's request ---------------------------------------- *)

(* The cell a reference such as B5 names, in either case, with spaces
   around it. *)
Definition parse_ref_text (s : PrimString.string) : option CellRef :=
  let t := str_upper (str_trim s) in
  let len := PrimString.length t in
  match read_ref (S (nat_of_int len)) t len 0 with
  | Some (r, i) => if PrimInt63.eqb i len then Some r else None
  | None => None
  end.

Definition parse_number (s : PrimString.string) : option PrimFloat.float :=
  match parse_int_literal s with
  | Some z => Some (float_of_z z)
  | None => parse_float_literal s
  end.

(* What cell [r] shows. *)
Definition shown (ls : loop_state) (r : CellRef) : PrimString.string :=
  fst (cell_display (ls_sheet ls) (ls_merges ls) nil (ls_formats ls) r).

Definition found_message (ls : loop_state) (target var : CellRef)
  : PrimString.string :=
  PrimString.cat (cell_label var)
    (PrimString.cat " is now "
      (PrimString.cat (shown ls var)
        (PrimString.cat ", which makes "
          (PrimString.cat (cell_label target)
            (PrimString.cat " "
              (PrimString.cat (shown ls target) ".")))))).

Definition missed_message (target var : CellRef) (goal_txt : PrimString.string)
  : PrimString.string :=
  PrimString.cat "No value of "
    (PrimString.cat (cell_label var)
      (PrimString.cat " brings "
        (PrimString.cat (cell_label target)
          (PrimString.cat " to " (PrimString.cat (str_trim goal_txt) "."))))).

(* Goal Seek from the dialog's texts: the cell to set, the value to
   reach and the cell to change.  The changed cell takes the value
   found, as one undo step.  Returns the workbook and a message on the
   outcome. *)
Definition do_goal_seek (ls : loop_state)
    (set_txt to_txt by_txt : PrimString.string)
  : loop_state * PrimString.string :=
  match parse_ref_text set_txt, parse_number to_txt, parse_ref_text by_txt with
  | Some t, Some goal, Some v =>
    match get_cell (ls_sheet ls) t, get_cell (ls_sheet ls) v with
    | CForm _, CForm _ =>
      (ls, "The cell to change must hold a value, not a formula.")
    | CForm _, _ =>
      match seek_cell (ls_sheet ls) t v goal with
      | Some c =>
        let ls' := commit_doc ls "goal seek" (commit_entry ls v "" (Some c)) in
        (ls', found_message ls' t v)
      | None => (ls, missed_message t v to_txt)
      end
    | _, _ => (ls, "The cell to set must hold a formula.")
    end
  | _, _, _ =>
    (ls, "Give the cell to set and the cell to change as references such as B5, and the value as a number.")
  end.

(* ----- Smoke tests ------------------------------------------------- *)

Definition seek_test_sheet (e : Expr) : Sheet :=
  set_cell (set_cell new_sheet (mkRef 0 0) (CLit 1%Z)) (mkRef 1 0) (CForm e).

(* B1 = A1 * 2 reaches 10 at the integer 5. *)
Theorem seek_int_exact_smoke :
  seek_cell (seek_test_sheet (EMul (ERef (mkRef 0 0)) (EInt 2%Z)))
    (mkRef 1 0) (mkRef 0 0) (fl 10) = Some (CLit 5%Z).
Proof. vm_compute. reflexivity. Qed.

(* B1 = A1 - 100 reaches -150 below the start. *)
Theorem seek_int_downward_smoke :
  seek_cell (seek_test_sheet (ESub (ERef (mkRef 0 0)) (EInt 100%Z)))
    (mkRef 1 0) (mkRef 0 0) (float_of_z (-150)%Z) = Some (CLit (-50)%Z).
Proof. vm_compute. reflexivity. Qed.

(* B1 = A1 * A1 reaches 2 only at a float. *)
Theorem seek_float_smoke :
  match seek_cell (seek_test_sheet (EMul (ERef (mkRef 0 0)) (ERef (mkRef 0 0))))
          (mkRef 1 0) (mkRef 0 0) (fl 2) with
  | Some (CFloat _) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(* B1 = A1 * 0 + 3 never reaches 5. *)
Theorem seek_unreachable_smoke :
  seek_cell (seek_test_sheet (EAdd (EMul (ERef (mkRef 0 0)) (EInt 0%Z)) (EInt 3%Z)))
    (mkRef 1 0) (mkRef 0 0) (fl 5) = None.
Proof. vm_compute. reflexivity. Qed.
