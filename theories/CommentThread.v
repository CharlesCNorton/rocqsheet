(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* A cell's comment thread: its comments, oldest first, each the
   author, the time it was written in seconds since 1970-01-01 UTC, and
   the text.  The type has a file of its own, as ValidationRule does,
   so that the extraction keeps the functions over it out of its
   struct; Comments.v holds them. *)

From Corelib Require Import PrimString.
From Stdlib Require Import List BinInt.

Inductive Thread : Type :=
  | mkThread : list (PrimString.string * Z * PrimString.string) -> Thread.
