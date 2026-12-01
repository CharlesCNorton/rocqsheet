(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Cell comments: each commented cell holds a thread of comments,
   oldest first, each with its author, the time it was written and its
   text.  Comments never take part in evaluation. *)

From Corelib Require Import PrimString.
From Stdlib Require Import List BinInt.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Export CommentThread.
Import ListNotations.
Import Rocqsheet.

(* A comment: its author, when it was written in seconds since
   1970-01-01 UTC, and its text. *)
Notation Comment := (PrimString.string * Z * PrimString.string)%type.

(* The thread of each commented cell. *)
Definition CommentMap : Type := list (CellRef * Thread).

Definition entries (t : Thread) : list Comment :=
  match t with mkThread es => es end.

Fixpoint lookup_thread (cm : CommentMap) (r : CellRef) : option Thread :=
  match cm with
  | nil => None
  | (r', t) :: rest =>
    if cellref_eqb r r' then Some t else lookup_thread rest r
  end.

Fixpoint remove_thread (cm : CommentMap) (r : CellRef) : CommentMap :=
  match cm with
  | nil => nil
  | (r', t) :: rest =>
    if cellref_eqb r r' then remove_thread rest r
    else (r', t) :: remove_thread rest r
  end.

(* The comments of cell [r], none when it has no thread. *)
Definition thread_of (cm : CommentMap) (r : CellRef) : list Comment :=
  match lookup_thread cm r with
  | Some t => entries t
  | None => nil
  end.

(* [cm] with comment [c] added at the end of cell [r]'s thread. *)
Definition add_comment (cm : CommentMap) (r : CellRef) (c : Comment)
  : CommentMap :=
  (r, mkThread (thread_of cm r ++ [c])) :: remove_thread cm r.

Definition has_comments (cm : CommentMap) (r : CellRef) : bool :=
  match thread_of cm r with
  | nil => false
  | _ => true
  end.

Theorem add_then_thread :
  forall cm r c, thread_of (add_comment cm r c) r = thread_of cm r ++ [c].
Proof.
  intros cm r c. unfold add_comment, thread_of. simpl.
  rewrite cellref_eqb_refl. reflexivity.
Qed.

Lemma remove_thread_other :
  forall cm r r', cellref_eqb r' r = false ->
    lookup_thread (remove_thread cm r) r' = lookup_thread cm r'.
Proof.
  induction cm as [| [k t] rest IH]; intros r r' Hne; simpl.
  - reflexivity.
  - destruct (cellref_eqb r k) eqn:Hrk.
    + rewrite IH by exact Hne.
      apply cellref_eqb_sound in Hrk. subst k.
      rewrite Hne. reflexivity.
    + simpl. destruct (cellref_eqb r' k); [reflexivity | apply IH; exact Hne].
Qed.

(* A comment on one cell leaves every other cell's thread alone. *)
Theorem add_leaves_others :
  forall cm r r' c, cellref_eqb r' r = false ->
    thread_of (add_comment cm r c) r' = thread_of cm r'.
Proof.
  intros cm r r' c Hne. unfold add_comment, thread_of. simpl.
  rewrite Hne. rewrite remove_thread_other by exact Hne. reflexivity.
Qed.
