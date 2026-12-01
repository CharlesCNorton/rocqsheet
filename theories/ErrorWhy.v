(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Why a formula evaluates to an error: the trace follows the failing
   operand, the referenced cell or the cell of a range that fails,
   the way the evaluator reads them, down to the part that fails with
   operands that do not, and names the reason.  Render.v prints the
   trace for the tooltip over a cell showing #ERR. *)

From Corelib Require Import PrimString PrimInt63 PrimFloat.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Inductive err_reason : Type :=
  (* The trace gave out before reaching the failing part. *)
  | RTooDeep : err_reason
  (* A reference to a deleted cell, which shows as #REF!. *)
  | RDeleted : err_reason
  (* A reference back to a cell whose evaluation is under way. *)
  | RCycle : CellRef -> err_reason
  (* A division, a remainder or a power that divides by zero. *)
  | RDivZero : Expr -> err_reason
  (* A search or lookup that finds no match. *)
  | RNotFound : Expr -> err_reason
  (* An index or parameter outside its range. *)
  | ROutside : Expr -> err_reason
  (* An order statistic or a variance over too few numbers. *)
  | RTooFew : Expr -> err_reason
  (* A RAND whose value was never drawn. *)
  | RNoDraw : err_reason
  (* A search for a rate, as IRR's, that finds none. *)
  | RNoSolution : Expr -> err_reason
  (* An operand of the wrong type, such as text in arithmetic. *)
  | RWrongType : Expr -> err_reason.

Definition is_err (r : EvalResult) : bool :=
  match r with EErr => true | _ => false end.

Definition ev (visited : VisitedSet) (s : Sheet) (e : Expr) : EvalResult :=
  eval_expr DEFAULT_FUEL visited s e.

Definition is_zero (r : EvalResult) : bool :=
  match r with
  | EVal z => Z.eqb z 0
  | EFVal f => PrimFloat.eqb f (PrimFloat.of_uint63 0)
  | _ => false
  end.

Definition is_negative (r : EvalResult) : bool :=
  match r with
  | EVal z => Z.ltb z 0
  | EFVal f => PrimFloat.ltb f (PrimFloat.of_uint63 0)
  | _ => false
  end.

(* Whether an integer index [r] falls outside 1..[n]. *)
Definition outside (r : EvalResult) (n : Z) : bool :=
  match r with
  | EVal z => orb (Z.ltb z 1) (Z.ltb n z)
  | _ => false
  end.

Definition span (a b : int) : Z := Z.add (Uint63.to_Z (PrimInt63.sub b a)) 1.

(* Which branch IF takes on a condition that is not an error. *)
Definition takes_then (r : EvalResult) : bool :=
  match r with
  | EVal z => negb (Z.eqb z 0)
  | EFVal f => float_nonzero f
  | EValB b => b
  | _ => true
  end.

(* The operands of [e] the evaluator reads, in order; IF and IFERROR
   are traced on their own. *)
Definition operands (e : Expr) : list Expr :=
  match e with
  | EAdd a b | ESub a b | EMul a b | EDiv a b | EEq a b | ELt a b
  | EGt a b | EMod a b | EPow a b | EAnd a b | EOr a b | EFAdd a b
  | EFSub a b | EFMul a b | EFDiv a b | EConcat a b | EBAnd a b
  | EBOr a b | EFind a b | EEdateF a b | EEomonthF a b => [a; b]
  | ENot a | ELen a | EBNot a | EUpper a | ELower a | ETrim a
  | EWeekdayF a | EToInt a | EToFloat a | EToStr a | EToBool a
  | EToDate a => [a]
  | ESubstr a b c | EDate3 a b c | EDatedif a b c => [a; b; c]
  | EReplaceS a b c d => [a; b; c; d]
  | ERank x _ _ | EPercentile x _ _ | ENpvZ x _ _ | EMatchV x _ _
  | EMatchA x _ _ => [x]
  | EVLookup x _ _ c | EHLookup x _ _ c | EVLookupA x _ _ c
  | EHLookupA x _ _ c => [x; c]
  | EIndex _ _ r c => [r; c]
  | ERandK _ lo hi => [lo; hi]
  | ETvm _ a b c d e => [a; b; c; d; e]
  | EIrr g _ _ => [g]
  | _ => []
  end.

(* The range whose cells [e] reads all of, when it reads one. *)
Definition range_read (e : Expr) : option (CellRef * CellRef) :=
  match e with
  | ESum tl br | EAvg tl br | EMin tl br | EMax tl br | ECountN tl br
  | ECountA tl br | ESumIf tl br _ _ _ | ECountIf tl br _ _
  | EAvgIf tl br _ _ _ | EVarSamp tl br | EVarPop tl br
  | EStdevSamp tl br | EStdevPop tl br | EMedian tl br | EModeV tl br
  | ERank _ tl br | EPercentile _ tl br | ENpvZ _ tl br
  | EIrr _ tl br => Some (tl, br)
  | _ => None
  end.

Fixpoint first_failing (visited : VisitedSet) (s : Sheet) (es : list Expr)
  : option Expr :=
  match es with
  | nil => None
  | e :: rest =>
    if is_err (ev visited s e) then Some e
    else first_failing visited s rest
  end.

Fixpoint failing_in_row (visited : VisitedSet) (s : Sheet) (row col hc : int)
    (fuel : nat) : option CellRef :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.ltb hc col then None
    else
      let r := mkRef col row in
      if is_err (ev visited s (ERef r)) then Some r
      else failing_in_row visited s row (PrimInt63.add col 1) hc fuel'
  end.

Fixpoint failing_in_rows (visited : VisitedSet) (s : Sheet) (lc hc row hr : int)
    (fuel : nat) : option CellRef :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.ltb hr row then None
    else
      match failing_in_row visited s row lc hc 260 with
      | Some r => Some r
      | None => failing_in_rows visited s lc hc (PrimInt63.add row 1) hr fuel'
      end
  end.

(* The first cell, row by row, of the range [e] reads that fails. *)
Definition failing_cell (visited : VisitedSet) (s : Sheet) (e : Expr)
  : option CellRef :=
  match range_read e with
  | Some (tl, br) =>
    failing_in_rows visited s (cell_col_of tl) (cell_col_of br)
      (cell_row_of tl) (cell_row_of br) 200
  | None => None
  end.

(* Why [e] fails when its operands do not. *)
Definition own_reason (visited : VisitedSet) (s : Sheet) (e : Expr)
  : err_reason :=
  match e with
  | EDiv _ b | EMod _ b | EFDiv _ b =>
    if is_zero (ev visited s b) then RDivZero e else RWrongType e
  | EPow a b =>
    if andb (is_zero (ev visited s a)) (is_negative (ev visited s b))
    then RDivZero e else RWrongType e
  | EFind _ _ | EMatchV _ _ _ | EMatchA _ _ _ => RNotFound e
  | EVLookup _ tl br c | EVLookupA _ tl br c =>
    if outside (ev visited s c) (span (cell_col_of tl) (cell_col_of br))
    then ROutside e else RNotFound e
  | EHLookup _ tl br c | EHLookupA _ tl br c =>
    if outside (ev visited s c) (span (cell_row_of tl) (cell_row_of br))
    then ROutside e else RNotFound e
  | EIndex _ _ _ _ | ENpvZ _ _ _ | ETvm _ _ _ _ _ _ => ROutside e
  | EIrr _ _ _ => RNoSolution e
  | EPercentile k _ _ =>
    match ev visited s k with
    | EVal v => if orb (Z.ltb v 0) (Z.ltb 100 v) then ROutside e else RTooFew e
    | _ => RWrongType e
    end
  | EMedian _ _ | EModeV _ _ | EVarSamp _ _ | EVarPop _ _
  | EStdevSamp _ _ | EStdevPop _ _ => RTooFew e
  | ERand => RNoDraw
  | _ => RWrongType e
  end.

(* The cells the trace of [e] passes through, outermost first, and why
   the part it ends at fails, for an [e] that evaluates to an error
   with the cells of [visited] under evaluation. *)
Fixpoint why (fuel : nat) (visited : VisitedSet) (s : Sheet) (e : Expr)
  : list CellRef * err_reason :=
  match fuel with
  | O => (nil, RTooDeep)
  | S fuel' =>
    match e with
    | ERef r =>
      if negb (valid_ref r) then (nil, RDeleted)
      else if is_visited visited r then (nil, RCycle r)
      else
        match get_cell s r with
        | CForm e' =>
          let '(p, rsn) := why fuel' (mark_visited visited r) s e' in
          (r :: p, rsn)
        | _ => (nil, RWrongType e)
        end
    | EIf c t f =>
      let rc := ev visited s c in
      if is_err rc then why fuel' visited s c
      else if takes_then rc then why fuel' visited s t
      else why fuel' visited s f
    | EIfErr _ b => why fuel' visited s b
    | _ =>
      match first_failing visited s (operands e) with
      | Some a => why fuel' visited s a
      | None =>
        match failing_cell visited s e with
        | Some r => why fuel' visited s (ERef r)
        | None => (nil, own_reason visited s e)
        end
      end
    end
  end.

(* The trace for the formula of cell [r] in [s]. *)
Definition why_cell (s : Sheet) (r : CellRef) (e : Expr)
  : list CellRef * err_reason :=
  why 64 (mark_visited empty_visited r) s e.

(* ----- Smoke tests ------------------------------------------------- *)

Definition a1 : CellRef := mkRef 0 0.
Definition b1 : CellRef := mkRef 1 0.
Definition c1 : CellRef := mkRef 2 0.
Definition a2 : CellRef := mkRef 0 1.

Theorem why_division_by_zero :
  let e := EDiv (EInt 1%Z) (ERef a1) in
  why_cell new_sheet b1 e = (nil, RDivZero e).
Proof. vm_compute. reflexivity. Qed.

(* B1 reads A1, whose formula divides by zero. *)
Theorem why_through_a_reference :
  let bad := EDiv (EInt 1%Z) (EInt 0%Z) in
  let s := set_cell new_sheet a1 (CForm bad) in
  why_cell s b1 (EAdd (ERef a1) (EInt 1%Z)) = ([a1], RDivZero bad).
Proof. vm_compute. reflexivity. Qed.

(* A1 reads B1, which reads A1 back. *)
Theorem why_cycle :
  let s := set_cell (set_cell new_sheet a1 (CForm (ERef b1))) b1 (CForm (ERef a1)) in
  why_cell s a1 (ERef b1) = ([b1], RCycle a1).
Proof. vm_compute. reflexivity. Qed.

(* C1 sums A1:A2, and A2 divides by zero. *)
Theorem why_in_a_range :
  let bad := EDiv (EInt 1%Z) (EInt 0%Z) in
  let s := set_cell new_sheet a2 (CForm bad) in
  why_cell s c1 (ESum a1 a2) = ([a2], RDivZero bad).
Proof. vm_compute. reflexivity. Qed.

(* IF traces the branch it takes. *)
Theorem why_takes_the_branch :
  let bad := EMod (EInt 5%Z) (EInt 0%Z) in
  why_cell new_sheet b1 (EIf (EInt 1%Z) bad (EInt 2%Z)) = (nil, RDivZero bad).
Proof. vm_compute. reflexivity. Qed.

Theorem why_index_outside :
  let e := EIndex a1 a2 (EInt 5%Z) (EInt 1%Z) in
  why_cell new_sheet b1 e = (nil, ROutside e).
Proof. vm_compute. reflexivity. Qed.
