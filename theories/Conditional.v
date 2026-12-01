(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Conditional formatting: rules that style the cells of a range on one
   sheet whose value meets a condition, with a text colour, a fill and
   bold.  The kernel value is untouched; only the rendering layer and
   the HTML export consult the rules. *)

From Stdlib Require Import List Bool BinInt.
From Corelib Require Import PrimString PrimInt63 PrimFloat.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Parser.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.
Local Open Scope pstring_scope.

(* The comparison a rule makes between a cell's value and its operand:
   above, at least, below, at most, equal, different, or, for text,
   containing it. *)
Inductive CondOp : Type :=
  | COGt | COGe | COLt | COLe | COEq | CONe | COContains.

Record CondRule : Type := mkCondRule
  { cr_sheet : int                 (* the sheet the rule belongs to *)
  ; cr_tl    : CellRef
  ; cr_br    : CellRef
  ; cr_op    : CondOp
  ; cr_value : PrimString.string   (* the operand, as typed *)
  ; cr_color : Z                   (* text 0xRRGGBB; 0 keeps the cell's *)
  ; cr_fill  : Z                   (* fill 0xRRGGBB; 0 for none *)
  ; cr_bold  : bool }.

(* The operators numbered as the dialog lists them. *)
Definition cond_op_of_z (z : Z) : CondOp :=
  if Z.eqb z 1%Z then COGe
  else if Z.eqb z 2%Z then COLt
  else if Z.eqb z 3%Z then COLe
  else if Z.eqb z 4%Z then COEq
  else if Z.eqb z 5%Z then CONe
  else if Z.eqb z 6%Z then COContains
  else COGt.

Definition z_of_cond_op (op : CondOp) : Z :=
  match op with
  | COGt => 0%Z
  | COGe => 1%Z
  | COLt => 2%Z
  | COLe => 3%Z
  | COEq => 4%Z
  | CONe => 5%Z
  | COContains => 6%Z
  end.

Theorem cond_op_z_round_trip : forall op,
  cond_op_of_z (z_of_cond_op op) = op.
Proof. intros []; reflexivity. Qed.

Definition show_cond_op (op : CondOp) : PrimString.string :=
  match op with
  | COGt => ">"
  | COGe => ">="
  | COLt => "<"
  | COLe => "<="
  | COEq => "="
  | CONe => "<>"
  | COContains => "contains"
  end.

(* Whether [r] lies in the range of rule [c]. *)
Definition cr_contains (r : CellRef) (c : CondRule) : bool :=
  andb (andb (PrimInt63.leb (cell_col_of (cr_tl c)) (cell_col_of r))
             (PrimInt63.leb (cell_col_of r) (cell_col_of (cr_br c))))
       (andb (PrimInt63.leb (cell_row_of (cr_tl c)) (cell_row_of r))
             (PrimInt63.leb (cell_row_of r) (cell_row_of (cr_br c)))).

(* The number an operand reads as, if it reads as one. *)
Definition operand_number (s : PrimString.string) : option PrimFloat.float :=
  match parse_int_literal s with
  | Some z => Some (float_of_z z)
  | None => parse_float_literal s
  end.

(* The number a value is, if it is one. *)
Definition value_number (v : EvalResult) : option PrimFloat.float :=
  match v with
  | EVal z => Some (float_of_z z)
  | EFVal f => Some f
  | _ => None
  end.

(* Two numbers compared by [op]. *)
Definition cmp_number (op : CondOp) (a b : PrimFloat.float) : bool :=
  match op with
  | COGt => PrimFloat.ltb b a
  | COGe => PrimFloat.leb b a
  | COLt => PrimFloat.ltb a b
  | COLe => PrimFloat.leb a b
  | COEq => PrimFloat.eqb a b
  | CONe => negb (PrimFloat.eqb a b)
  | COContains => false
  end.

(* Two texts compared by [op] with their letters in lower case: in
   byte order for the orderings, and for [COContains] whether the
   first holds the second. *)
Definition cmp_text (op : CondOp) (a b : PrimString.string) : bool :=
  let a' := str_lower a in
  let b' := str_lower b in
  match op with
  | COContains => Z.ltb 0 (str_find b' a')
  | COEq => str_eqb a' b'
  | CONe => negb (str_eqb a' b')
  | COGt => match PrimString.compare a' b' with Gt => true | _ => false end
  | COGe => match PrimString.compare a' b' with Lt => false | _ => true end
  | COLt => match PrimString.compare a' b' with Lt => true | _ => false end
  | COLe => match PrimString.compare a' b' with Gt => false | _ => true end
  end.

Theorem cmp_text_le_not_gt : forall a b,
  cmp_text COLe a b = negb (cmp_text COGt a b).
Proof.
  intros a b. unfold cmp_text.
  destruct (PrimString.compare (str_lower a) (str_lower b)); reflexivity.
Qed.

Theorem cmp_text_ge_not_lt : forall a b,
  cmp_text COGe a b = negb (cmp_text COLt a b).
Proof.
  intros a b. unfold cmp_text.
  destruct (PrimString.compare (str_lower a) (str_lower b)); reflexivity.
Qed.

Theorem cmp_text_contains_smoke :
  cmp_text COContains "Overdue invoice" "DUE" = true
  /\ cmp_text COContains "paid" "due" = false.
Proof. vm_compute. split; reflexivity. Qed.

(* Whether a cell whose value is [v], shown as [shown], meets [op]
   against [operand].  An error meets nothing.  Against an operand that
   reads as a number, a number compares as a number and any other value
   is only different from it; against any other operand the shown text
   compares with it. *)
Definition cond_holds (op : CondOp) (operand : PrimString.string)
    (v : EvalResult) (shown : PrimString.string) : bool :=
  match v with
  | EErr | EFuel => false
  | _ =>
    let o := str_trim operand in
    match op with
    | COContains => cmp_text COContains shown o
    | _ =>
      match operand_number o with
      | Some b =>
        match value_number v with
        | Some a => cmp_number op a b
        | None => match op with CONe => true | _ => false end
        end
      | None => cmp_text op shown o
      end
    end
  end.

(* The first rule of sheet [k] whose range holds [r] and whose
   condition the cell's value [v], shown as [shown], meets. *)
Fixpoint match_rule (rs : list CondRule) (k : int) (r : CellRef)
    (v : EvalResult) (shown : PrimString.string) : option CondRule :=
  match rs with
  | nil => None
  | c :: rest =>
    if andb (andb (PrimInt63.eqb (cr_sheet c) k) (cr_contains r c))
            (cond_holds (cr_op c) (cr_value c) v shown)
    then Some c
    else match_rule rest k r v shown
  end.

(* Whether a rule of sheet [k] covers [r] at all. *)
Fixpoint any_rule_at (rs : list CondRule) (k : int) (r : CellRef) : bool :=
  match rs with
  | nil => false
  | c :: rest =>
    if andb (PrimInt63.eqb (cr_sheet c) k) (cr_contains r c) then true
    else any_rule_at rest k r
  end.

(* The rules of sheet [k], in order. *)
Fixpoint rules_of_sheet (rs : list CondRule) (k : int) : list CondRule :=
  match rs with
  | nil => nil
  | c :: rest =>
    if PrimInt63.eqb (cr_sheet c) k then c :: rules_of_sheet rest k
    else rules_of_sheet rest k
  end.

(* [rs] without the [n]th rule of sheet [k], counting from 0. *)
Fixpoint drop_sheet_rule (rs : list CondRule) (k : int) (n : nat)
  : list CondRule :=
  match rs with
  | nil => nil
  | c :: rest =>
    if PrimInt63.eqb (cr_sheet c) k then
      match n with
      | O => rest
      | S n' => c :: drop_sheet_rule rest k n'
      end
    else c :: drop_sheet_rule rest k n
  end.

(* Rule [c] on sheet [k] instead. *)
Definition rule_on_sheet (k : int) (c : CondRule) : CondRule :=
  mkCondRule k (cr_tl c) (cr_br c) (cr_op c) (cr_value c) (cr_color c)
    (cr_fill c) (cr_bold c).

(* Rule [c] over the range [tl:br] instead. *)
Definition rule_over (tl br : CellRef) (c : CondRule) : CondRule :=
  mkCondRule (cr_sheet c) tl br (cr_op c) (cr_value c) (cr_color c)
    (cr_fill c) (cr_bold c).

(* How a cell is styled: its text colour (0 for the theme's), its fill
   (0 for none) and whether it is bold. *)
Record CellStyle : Type := mkStyle
  { st_color : Z
  ; st_fill  : Z
  ; st_bold  : bool }.

(* The style of a cell with text colour [color] and boldness [bold] of
   its own, under the rule [m] it meets, if any: the rule's colour when
   it gives one, its fill, and bold when either is. *)
Definition styled (m : option CondRule) (color : Z) (bold : bool) : CellStyle :=
  match m with
  | Some c =>
    mkStyle (if Z.eqb (cr_color c) 0%Z then color else cr_color c)
            (cr_fill c) (orb bold (cr_bold c))
  | None => mkStyle color 0%Z bold
  end.
