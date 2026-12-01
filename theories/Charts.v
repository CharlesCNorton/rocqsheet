(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Charts: a chart draws the numbers of a range, as a line, bars, a pie,
   points, a filled area or a histogram of how often values occur,
   with a title and axis labels, without modifying the sheet. *)

From Stdlib Require Import List BinInt.
From Corelib Require Import PrimInt63.
From Corelib Require PrimString.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

Inductive ChartKind : Type :=
  | ChartLine
  | ChartBar
  | ChartPie
  | ChartScatter
  | ChartArea
  | ChartHistogram.

(* An empty title shows the kind's name; empty axis labels show
   nothing. *)
Record Chart : Type := mkChart
  { chart_kind   : ChartKind
  ; chart_tl     : CellRef
  ; chart_br     : CellRef
  ; chart_title  : PrimString.string
  ; chart_xlabel : PrimString.string
  ; chart_ylabel : PrimString.string }.

Definition Charts : Type := list Chart.

(* The kind the New Chart dialog's choice [k] names, in its order:
   line, bar, pie, scatter, area, histogram. *)
Definition chart_kind_of_z (k : Z) : ChartKind :=
  if Z.eqb k 1 then ChartBar
  else if Z.eqb k 2 then ChartPie
  else if Z.eqb k 3 then ChartScatter
  else if Z.eqb k 4 then ChartArea
  else if Z.eqb k 5 then ChartHistogram
  else ChartLine.

Definition no_charts : Charts := [].

Definition add_chart (cs : Charts) (c : Chart) : Charts := c :: cs.

Theorem add_chart_increases_count :
  forall cs c,
    length (add_chart cs c) = S (length cs).
Proof. reflexivity. Qed.
