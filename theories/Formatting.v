(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Cell-formatting metadata: bold / colour / borders / alignment.
   These are display-layer attributes that never affect [eval_cell];
   the kernel projects them away. *)

From Stdlib Require Import List BinInt.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import NumberFormat.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Inductive Align : Type := AlignLeft | AlignCenter | AlignRight.

Record CellFormat : Type := mkFormat
  { fmt_bold      : bool
  ; fmt_color_rgb : Z       (* Packed 0xRRGGBB *)
  ; fmt_border    : bool
  ; fmt_align     : Align
  ; fmt_number    : NumberFormat
  (* Whether the cell refuses new contents while its sheet is
     protected.  Cells are locked unless unlocked. *)
  ; fmt_locked    : bool }.

Definition default_format : CellFormat :=
  mkFormat false 0%Z false AlignLeft NFInteger true.

(* Whether [f] is the default format, which needs no entry. *)
Definition format_is_default (f : CellFormat) : bool :=
  andb (andb (negb (fmt_bold f)) (Z.eqb (fmt_color_rgb f) 0%Z))
       (andb (andb (negb (fmt_border f)) (fmt_locked f))
             (andb (match fmt_align f with AlignLeft => true | _ => false end)
                   (match fmt_number f with NFInteger => true | _ => false end))).

(* [f] with bold set to [b]. *)
Definition with_bold (f : CellFormat) (b : bool) : CellFormat :=
  mkFormat b (fmt_color_rgb f) (fmt_border f) (fmt_align f) (fmt_number f)
    (fmt_locked f).

(* [f] locked when [l], unlocked otherwise. *)
Definition with_locked (f : CellFormat) (l : bool) : CellFormat :=
  mkFormat (fmt_bold f) (fmt_color_rgb f) (fmt_border f) (fmt_align f)
    (fmt_number f) l.

Definition FormatMap : Type := list (CellRef * CellFormat).

Fixpoint lookup_format (fm : FormatMap) (r : CellRef) : CellFormat :=
  match fm with
  | nil => default_format
  | (r', f) :: rest =>
    if cellref_eqb r r' then f else lookup_format rest r
  end.

Fixpoint remove_format (fm : FormatMap) (r : CellRef) : FormatMap :=
  match fm with
  | nil => nil
  | (r', f) :: rest =>
    if cellref_eqb r r' then remove_format rest r
    else (r', f) :: remove_format rest r
  end.

Definition put_format (fm : FormatMap) (r : CellRef) (f : CellFormat)
    : FormatMap :=
  (r, f) :: remove_format fm r.

Theorem put_then_lookup_format :
  forall fm r f, lookup_format (put_format fm r f) r = f.
Proof.
  intros fm r f. unfold put_format. simpl.
  rewrite cellref_eqb_refl. reflexivity.
Qed.

(* Setting one cell's format leaves every other cell's format alone. *)
Theorem put_format_other :
  forall fm r r' f,
    cellref_eqb r' r = false ->
    lookup_format (put_format fm r f) r' = lookup_format fm r'.
Proof.
  intros fm r r' f Hne. unfold put_format. simpl. rewrite Hne.
  induction fm as [|[r0 f0] rest IH]; simpl; [reflexivity|].
  destruct (cellref_eqb r r0) eqn:E.
  - apply cellref_eqb_sound in E. subst r0. rewrite Hne. exact IH.
  - simpl. destruct (cellref_eqb r' r0); [reflexivity | exact IH].
Qed.

Theorem remove_then_lookup_format :
  forall fm r, lookup_format (remove_format fm r) r = default_format.
Proof.
  induction fm as [|[r0 f0] rest IH]; intros r; simpl; [reflexivity|].
  destruct (cellref_eqb r r0) eqn:E; [apply IH|].
  simpl. rewrite E. apply IH.
Qed.
