(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Per-cell input validation.  A rule constrains what literal text a
   commit may land in its cell: an integer range ("0..100") or an
   enumerated set ("Yes|No|Maybe").  Rules are stored per CellRef on
   loop_state and enforced by [commit_to]; a violating commit leaves
   the cell unchanged and surfaces through the parse-error channel. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Export ValidationRule.
Import ListNotations.
Import Rocqsheet.

Open Scope int63_scope.
Local Open Scope pstring_scope.

Definition ValidationMap : Type := list (CellRef * ValidationRule).

Fixpoint lookup_validation (vm : ValidationMap) (r : CellRef)
  : option ValidationRule :=
  match vm with
  | nil => None
  | (r', v) :: rest =>
    if cellref_eqb r r' then Some v else lookup_validation rest r
  end.

Fixpoint remove_validation (vm : ValidationMap) (r : CellRef)
  : ValidationMap :=
  match vm with
  | nil => nil
  | (r', v) :: rest =>
    if cellref_eqb r r' then remove_validation rest r
    else (r', v) :: remove_validation rest r
  end.

Definition put_validation (vm : ValidationMap) (r : CellRef)
    (v : ValidationRule) : ValidationMap :=
  (r, v) :: remove_validation vm r.

Theorem put_then_lookup_validation :
  forall vm r v, lookup_validation (put_validation vm r v) r = Some v.
Proof.
  intros vm r v. unfold put_validation. simpl.
  rewrite cellref_eqb_refl. reflexivity.
Qed.

Theorem remove_then_lookup_validation_nil :
  forall r v, lookup_validation (remove_validation [(r, v)] r) r = None.
Proof.
  intros r v. simpl. rewrite cellref_eqb_refl. reflexivity.
Qed.

Fixpoint mem_str (x : PrimString.string) (xs : list PrimString.string)
  : bool :=
  match xs with
  | nil => false
  | y :: rest => if str_eqb x y then true else mem_str x rest
  end.

(* Whether the committed text [txt] satisfies [vr].  An integer rule
   demands an integer literal inside the closed range; an enumeration
   demands the trimmed text equal one of the alternatives.  The
   integer parse is the kernel's [str_to_z] over trimmed text — its
   fuel is the concrete STR_FUEL, so the checker stays computable by
   vm_compute (the Parser-side scanners are fueled through the opaque
   [nat_of_int] axiom, which the VM cannot run). *)
Definition check_rule (vr : ValidationRule) (txt : PrimString.string)
  : bool :=
  match vr with
  | VRIntBetween lo hi =>
    match str_to_z (str_trim txt) with
    | Some v => andb (Z.leb lo v) (Z.leb v hi)
    | None => false
    end
  | VROneOf xs => mem_str (str_trim txt) xs
  end.

(* ----- Rule surface syntax ----------------------------------------- *)
(* "lo..hi" is an integer range; anything else splits on '|' into an
   enumeration.  An unparseable range (bad literals, lo > hi) is
   rejected rather than degraded. *)

Fixpoint split_bar_aux (s : PrimString.string) (len i seg : int)
    (acc : list PrimString.string) (fuel : nat)
  : list PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then
      PrimString.sub s seg (PrimInt63.sub i seg) :: acc
    else if PrimInt63.eqb (PrimString.get s i) 124 (* '|' *) then
      split_bar_aux s len (PrimInt63.add i 1) (PrimInt63.add i 1)
        (PrimString.sub s seg (PrimInt63.sub i seg) :: acc) fuel'
    else split_bar_aux s len (PrimInt63.add i 1) seg acc fuel'
  end.

Definition split_bar (s : PrimString.string) : list PrimString.string :=
  let len := PrimString.length s in
  rev (split_bar_aux s len 0 0 nil STR_FUEL).

(* The trimmed alternatives, empty ones dropped. *)
Fixpoint trim_all (xs : list PrimString.string)
  : list PrimString.string :=
  match xs with
  | nil => nil
  | x :: rest =>
    let t := str_trim x in
    if PrimInt63.eqb (PrimString.length t) 0 then trim_all rest
    else t :: trim_all rest
  end.

(* Blank text is no rule. *)
Definition rule_of_text (s : PrimString.string)
  : option ValidationRule :=
  if PrimInt63.eqb (PrimString.length (str_trim s)) 0 then None
  else
  let p := str_find ".."%pstring s in
  if Z.ltb 0%Z p then
    let len := PrimString.length s in
    let i := Uint63.of_Z (Z.sub p 1%Z) in
    let lo_str := PrimString.sub s 0 i in
    let hi_start := PrimInt63.add i 2 in
    let hi_str := PrimString.sub s hi_start (PrimInt63.sub len hi_start) in
    match str_to_z (str_trim lo_str), str_to_z (str_trim hi_str) with
    | Some lo, Some hi =>
      if Z.leb lo hi then Some (VRIntBetween lo hi) else None
    | _, _ => None
    end
  else
    match trim_all (split_bar s) with
    | nil => None
    | xs => Some (VROneOf xs)
    end.

Theorem check_rule_between_inside :
  check_rule (VRIntBetween 0%Z 100%Z) "50"%pstring = true.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_between_boundary :
  check_rule (VRIntBetween 0%Z 100%Z) "100"%pstring = true.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_between_outside :
  check_rule (VRIntBetween 0%Z 100%Z) "101"%pstring = false.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_between_non_integer :
  check_rule (VRIntBetween 0%Z 100%Z) "abc"%pstring = false.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_oneof_hit :
  check_rule (VROneOf ["Yes"; "No"]) "Yes"%pstring = true.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_oneof_trims :
  check_rule (VROneOf ["Yes"; "No"]) "  Yes "%pstring = true.
Proof. vm_compute. reflexivity. Qed.

Theorem check_rule_oneof_miss :
  check_rule (VROneOf ["Yes"; "No"]) "Maybe"%pstring = false.
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_range :
  rule_of_text "0..100"%pstring = Some (VRIntBetween 0%Z 100%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_negative_range :
  rule_of_text "-5..5"%pstring = Some (VRIntBetween (-5)%Z 5%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_reversed_range_rejected :
  rule_of_text "10..2"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_enumeration :
  rule_of_text "Yes|No|Maybe"%pstring
  = Some (VROneOf ["Yes"; "No"; "Maybe"]).
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_single_alternative :
  rule_of_text "Locked"%pstring = Some (VROneOf ["Locked"]).
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_empty : rule_of_text ""%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_blank : rule_of_text "   "%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem rule_of_text_drops_empty_alternatives :
  rule_of_text "Yes||No|"%pstring = Some (VROneOf ["Yes"; "No"]).
Proof. vm_compute. reflexivity. Qed.
