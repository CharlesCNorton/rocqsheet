(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Filters: hidden cells, which evaluate as empty, and the column
   filters the grid applies, which hide the rows whose cell in a
   filtered column shows one of the texts that column's filter
   hides. *)
From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List Bool BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Definition HiddenSet : Type := list CellRef.

Fixpoint is_hidden (hs : HiddenSet) (r : CellRef) : bool :=
  match hs with
  | nil => false
  | r' :: rest => if cellref_eqb r r' then true else is_hidden rest r
  end.

Fixpoint remove_hidden (hs : HiddenSet) (r : CellRef) : HiddenSet :=
  match hs with
  | nil => nil
  | r' :: rest =>
    if cellref_eqb r r' then remove_hidden rest r
    else r' :: remove_hidden rest r
  end.

Definition hide (hs : HiddenSet) (r : CellRef) : HiddenSet :=
  if is_hidden hs r then hs else r :: hs.

Definition unhide (hs : HiddenSet) (r : CellRef) : HiddenSet :=
  remove_hidden hs r.

Theorem hide_then_check : forall hs r, is_hidden (hide hs r) r = true.
Proof.
  intros hs r. unfold hide.
  destruct (is_hidden hs r) eqn:Hh.
  - exact Hh.
  - simpl. rewrite cellref_eqb_refl. reflexivity.
Qed.

(* A filter-aware evaluator: hidden cells appear empty; visible
   cells delegate to the underlying [eval_cell].  This is what the
   display layer should consume. *)
Definition eval_with_filter (fuel : nat) (hs : HiddenSet)
                            (s : Sheet) (r : CellRef) : EvalResult :=
  if is_hidden hs r then EVal 0%Z else eval_cell fuel s r.

Theorem eval_with_filter_visible :
  forall fuel hs s r,
    is_hidden hs r = false ->
    eval_with_filter fuel hs s r = eval_cell fuel s r.
Proof.
  intros. unfold eval_with_filter. rewrite H. reflexivity.
Qed.

Theorem eval_with_filter_hidden :
  forall fuel hs s r,
    is_hidden hs r = true ->
    eval_with_filter fuel hs s r = EVal 0%Z.
Proof.
  intros. unfold eval_with_filter. rewrite H. reflexivity.
Qed.

(* Hiding one cell leaves every other cell's filtered value alone. *)
Theorem hide_other_cell_unchanged :
  forall fuel hs s r r',
    cellref_eqb r' r = false ->
    eval_with_filter fuel (hide hs r) s r' = eval_with_filter fuel hs s r'.
Proof.
  intros fuel hs s r r' Hne. unfold eval_with_filter, hide.
  destruct (is_hidden hs r); [reflexivity|].
  simpl. rewrite Hne. reflexivity.
Qed.

(* Unhide reverses hide for a freshly-hidden cell. *)
Theorem unhide_after_hide_smoke :
  forall hs r,
    is_hidden hs r = false ->
    is_hidden (unhide (hide hs r) r) r = false.
Proof.
  intros hs r Hnh. unfold hide, unhide. rewrite Hnh. simpl.
  rewrite cellref_eqb_refl.
  induction hs as [|h rest IH]; simpl.
  - reflexivity.
  - destruct (cellref_eqb r h) eqn:E.
    + simpl in Hnh. rewrite E in Hnh. discriminate.
    + simpl. rewrite E. apply IH. simpl in Hnh. rewrite E in Hnh. exact Hnh.
Qed.

(* ----- Column filters --------------------------------------------- *)

Local Open Scope pstring_scope.

(* Each filtered column with the texts its filter hides. *)
Definition ColumnFilters : Type := list (int * list PrimString.string).

Definition text_eqb (a b : PrimString.string) : bool :=
  match PrimString.compare a b with Eq => true | _ => false end.

Fixpoint mem_text (t : PrimString.string) (ts : list PrimString.string) : bool :=
  match ts with
  | nil => false
  | x :: rest => if text_eqb t x then true else mem_text t rest
  end.

(* The texts column [c]'s filter hides; none when it has no filter. *)
Fixpoint hidden_of (fs : ColumnFilters) (c : int) : list PrimString.string :=
  match fs with
  | nil => nil
  | (c', h) :: rest => if PrimInt63.eqb c c' then h else hidden_of rest c
  end.

Fixpoint drop_filter (fs : ColumnFilters) (c : int) : ColumnFilters :=
  match fs with
  | nil => nil
  | (c', h) :: rest =>
    if PrimInt63.eqb c c' then drop_filter rest c else (c', h) :: drop_filter rest c
  end.

(* The filters with column [c]'s hiding [h]; hiding nothing removes the
   column's filter. *)
Definition set_filter (fs : ColumnFilters) (c : int) (h : list PrimString.string)
  : ColumnFilters :=
  match h with
  | nil => drop_filter fs c
  | _ => (c, h) :: drop_filter fs c
  end.

Definition filtered (fs : ColumnFilters) (c : int) : bool :=
  match hidden_of fs c with nil => false | _ => true end.

(* [t] put into the ascending list [ts] unless it is there already. *)
Fixpoint insert_text (t : PrimString.string) (ts : list PrimString.string)
  : list PrimString.string :=
  match ts with
  | nil => [t]
  | x :: rest =>
    match PrimString.compare t x with
    | Eq => ts
    | Lt => t :: ts
    | Gt => x :: insert_text t rest
    end
  end.

(* The texts, each ended by the unit separator, byte 31: the form the
   filter popup takes them in. *)
Definition unit_sep : PrimString.string := PrimString.make 1 31.

Fixpoint join_texts (ts : list PrimString.string) : PrimString.string :=
  match ts with
  | nil => ""
  | t :: rest => PrimString.cat t (PrimString.cat unit_sep (join_texts rest))
  end.

Fixpoint split_from (s : PrimString.string) (len start i : int) (fuel : nat)
  : list PrimString.string :=
  match fuel with
  | O => nil
  | S fuel' =>
    if PrimInt63.leb len i then nil
    else if PrimInt63.eqb (PrimString.get s i) 31
    then PrimString.sub s start (PrimInt63.sub i start)
           :: split_from s len (PrimInt63.add i 1) (PrimInt63.add i 1) fuel'
    else split_from s len start (PrimInt63.add i 1) fuel'
  end.

(* The texts [join_texts] joined. *)
Definition split_texts (s : PrimString.string) : list PrimString.string :=
  let len := PrimString.length s in
  split_from s len 0 0 (S (Z.to_nat (Uint63.to_Z len))).

Theorem set_filter_hides : forall fs c t ts,
  hidden_of (set_filter fs c (t :: ts)) c = t :: ts.
Proof.
  intros. simpl. rewrite Uint63.eqb_refl. reflexivity.
Qed.

Lemma split_join_smoke :
  split_texts (join_texts ["a"; ""; "b c"]) = ["a"; ""; "b c"]
  /\ split_texts (join_texts [""]) = [""]
  /\ split_texts (join_texts []) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma insert_text_smoke :
  insert_text "b" (insert_text "c" (insert_text "a" (insert_text "b" [])))
  = ["a"; "b"; "c"].
Proof. vm_compute. reflexivity. Qed.
