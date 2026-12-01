(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* A cell's validation rule: an integer range or a set of accepted
   texts.  The type has a file of its own because Crane turns a
   function that takes the type, when it sits in the type's file, into
   a method of the type's C++ struct; the generated header emits that
   struct ahead of the [Validation] struct the methods would call into,
   so the functions stay in [Validation]. *)

From Corelib Require Import PrimString.
From Stdlib Require Import List BinInt.

Inductive ValidationRule : Type :=
  | VRIntBetween : Z -> Z -> ValidationRule
  | VROneOf : list PrimString.string -> ValidationRule.
