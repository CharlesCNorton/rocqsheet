(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Fuel monotonicity of the evaluator: once [eval_expr], or any other
   function of its mutual block, gives a result other than fuel
   exhaustion, more fuel gives the same result.  The algebraic
   identities over compound formula trees that need it follow.  This
   file is separate from [Rocqsheet], so the modules built on the
   kernel do not wait for the proof. *)

From Stdlib Require Import List BinInt PArray Lia.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Corelib Require Import PrimInt63 Uint63Axioms.
From Corelib Require PrimFloat FloatAxioms.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

Open Scope int63.

(* --- Fuel monotonicity over the three-state result --------------- *)

Lemma combine_bin_left_not_fuel :
  forall op ra rb,
    combine_bin op ra rb <> EFuel ->
    ra <> EFuel.
Proof. intros op ra rb H Heq. subst. simpl in H. congruence. Qed.

Lemma combine_bin_right_not_fuel :
  forall op ra rb,
    combine_bin op ra rb <> EFuel ->
    rb <> EFuel.
Proof.
  intros op ra rb H Heq. subst. destruct ra; simpl in H; congruence.
Qed.

Lemma combine_bin_monotone_eq :
  forall op ra ra' rb rb',
    (ra <> EFuel -> ra' = ra) ->
    (rb <> EFuel -> rb' = rb) ->
    combine_bin op ra rb <> EFuel ->
    combine_bin op ra' rb' = combine_bin op ra rb.
Proof.
  intros op ra ra' rb rb' Ha Hb Hnf.
  rewrite (Ha (combine_bin_left_not_fuel _ _ _ Hnf)).
  rewrite (Hb (combine_bin_right_not_fuel _ _ _ Hnf)).
  reflexivity.
Qed.

Lemma combine_binf_left_not_fuel :
  forall op ra rb,
    combine_binf op ra rb <> EFuel ->
    ra <> EFuel.
Proof. intros op ra rb H Heq. subst. simpl in H. congruence. Qed.

Lemma combine_binf_right_not_fuel :
  forall op ra rb,
    combine_binf op ra rb <> EFuel ->
    rb <> EFuel.
Proof.
  intros op ra rb H Heq. subst. destruct ra; simpl in H; congruence.
Qed.

Lemma combine_binf_monotone_eq :
  forall op ra ra' rb rb',
    (ra <> EFuel -> ra' = ra) ->
    (rb <> EFuel -> rb' = rb) ->
    combine_binf op ra rb <> EFuel ->
    combine_binf op ra' rb' = combine_binf op ra rb.
Proof.
  intros op ra ra' rb rb' Ha Hb Hnf.
  rewrite (Ha (combine_binf_left_not_fuel _ _ _ Hnf)).
  rewrite (Hb (combine_binf_right_not_fuel _ _ _ Hnf)).
  reflexivity.
Qed.

Lemma combine_bins_left_not_fuel :
  forall op ra rb,
    combine_bins op ra rb <> EFuel ->
    ra <> EFuel.
Proof. intros op ra rb H Heq. subst. simpl in H. congruence. Qed.

Lemma combine_bins_right_not_fuel :
  forall op ra rb,
    combine_bins op ra rb <> EFuel ->
    rb <> EFuel.
Proof.
  intros op ra rb H Heq. subst. destruct ra; simpl in H; congruence.
Qed.

Lemma combine_bins_monotone_eq :
  forall op ra ra' rb rb',
    (ra <> EFuel -> ra' = ra) ->
    (rb <> EFuel -> rb' = rb) ->
    combine_bins op ra rb <> EFuel ->
    combine_bins op ra' rb' = combine_bins op ra rb.
Proof.
  intros op ra ra' rb rb' Ha Hb Hnf.
  rewrite (Ha (combine_bins_left_not_fuel _ _ _ Hnf)).
  rewrite (Hb (combine_bins_right_not_fuel _ _ _ Hnf)).
  reflexivity.
Qed.

Lemma combine_num_left_not_fuel :
  forall opz opf ra rb,
    combine_num opz opf ra rb <> EFuel ->
    ra <> EFuel.
Proof. intros opz opf ra rb H Heq. subst. simpl in H. congruence. Qed.

Lemma combine_num_right_not_fuel :
  forall opz opf ra rb,
    combine_num opz opf ra rb <> EFuel ->
    rb <> EFuel.
Proof.
  intros opz opf ra rb H Heq. subst. destruct ra; simpl in H; congruence.
Qed.

Lemma combine_num_monotone_eq :
  forall opz opf ra ra' rb rb',
    (ra <> EFuel -> ra' = ra) ->
    (rb <> EFuel -> rb' = rb) ->
    combine_num opz opf ra rb <> EFuel ->
    combine_num opz opf ra' rb' = combine_num opz opf ra rb.
Proof.
  intros opz opf ra ra' rb rb' Ha Hb Hnf.
  rewrite (Ha (combine_num_left_not_fuel _ _ _ _ Hnf)).
  rewrite (Hb (combine_num_right_not_fuel _ _ _ _ Hnf)).
  reflexivity.
Qed.

Lemma combine_truth_left_not_fuel :
  forall op ra rb,
    combine_truth op ra rb <> EFuel ->
    ra <> EFuel.
Proof. intros op ra rb H Heq. subst. simpl in H. congruence. Qed.

Lemma combine_truth_right_not_fuel :
  forall op ra rb,
    combine_truth op ra rb <> EFuel ->
    rb <> EFuel.
Proof.
  intros op ra rb H Heq. subst. destruct ra; simpl in H; congruence.
Qed.

Lemma combine_truth_monotone_eq :
  forall op ra ra' rb rb',
    (ra <> EFuel -> ra' = ra) ->
    (rb <> EFuel -> rb' = rb) ->
    combine_truth op ra rb <> EFuel ->
    combine_truth op ra' rb' = combine_truth op ra rb.
Proof.
  intros op ra ra' rb rb' Ha Hb Hnf.
  rewrite (Ha (combine_truth_left_not_fuel _ _ _ Hnf)).
  rewrite (Hb (combine_truth_right_not_fuel _ _ _ Hnf)).
  reflexivity.
Qed.

(* Proves [eval_expr f v st y <> EFuel] from [Hnf], which says that a
   match over the results of an operator's arguments is not [EFuel],
   for a match that gives [EFuel] whenever one of its arguments does:
   with [y] at [EFuel], the cases of the arguments before it reduce
   the match to [EFuel]. *)
Ltac not_fuel_arg Hnf :=
  let E := fresh "E" in
  intro E; rewrite E in Hnf;
  repeat match type of Hnf with
         | context [eval_expr ?f ?v ?st ?y] => destruct (eval_expr f v st y)
         end;
  apply Hnf; reflexivity.

Lemma fuel_monotone_all : forall fuel,
  (forall e fuel' visited s,
     fuel <= fuel' ->
     eval_expr fuel visited s e <> EFuel ->
     eval_expr fuel' visited s e = eval_expr fuel visited s e) /\
  (forall r fuel' visited s,
     fuel <= fuel' ->
     eval_at_ref fuel visited s r <> EFuel ->
     eval_at_ref fuel' visited s r = eval_at_ref fuel visited s r) /\
  (forall k op lit dc dr col hc row acc fuel' visited s,
     fuel <= fuel' ->
     walk_cols fuel k op lit dc dr visited s col hc row acc <> EFuel ->
     walk_cols fuel' k op lit dc dr visited s col hc row acc =
     walk_cols fuel k op lit dc dr visited s col hc row acc) /\
  (forall k op lit dc dr lc hc row hr acc fuel' visited s,
     fuel <= fuel' ->
     walk_rows fuel k op lit dc dr visited s lc hc row hr acc <> EFuel ->
     walk_rows fuel' k op lit dc dr visited s lc hc row hr acc =
     walk_rows fuel k op lit dc dr visited s lc hc row hr acc) /\
  (forall col hc row acc fuel' visited s,
     fuel <= fuel' ->
     walk_list_cols fuel visited s col hc row acc <> None ->
     walk_list_cols fuel' visited s col hc row acc =
     walk_list_cols fuel visited s col hc row acc) /\
  (forall lc hc row hr acc fuel' visited s,
     fuel <= fuel' ->
     walk_list_rows fuel visited s lc hc row hr acc <> None ->
     walk_list_rows fuel' visited s lc hc row hr acc =
     walk_list_rows fuel visited s lc hc row hr acc) /\
  (forall x dx dy col row hc hr step approx bs bv fuel' visited s,
     fuel <= fuel' ->
     lookup_scan fuel x dx dy visited s col row hc hr step approx bs bv
       <> EFuel ->
     lookup_scan fuel' x dx dy visited s col row hc hr step approx bs bv =
     lookup_scan fuel x dx dy visited s col row hc hr step approx bs bv).
Proof.
  induction fuel as [|fuel IH].
  - split; [|split; [|split; [|split; [|split; [|split]]]]];
      intros until s; intros _ Hnf; simpl in *; congruence.
  - destruct IH as [IHe [IHr [IHwc [IHwr [IHlc [IHlr IHls]]]]]].
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    + (* eval_expr *)
      intros e fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct e;
        try (apply combine_bin_monotone_eq; try assumption;
             intros Hr; apply IHe; assumption);
        try (apply combine_binf_monotone_eq; try assumption;
             intros Hr; apply IHe; assumption);
        try (apply combine_bins_monotone_eq; try assumption;
             intros Hr; apply IHe; assumption);
        try (apply combine_num_monotone_eq; try assumption;
             intros Hr; apply IHe; assumption);
        try (apply combine_truth_monotone_eq; try assumption;
             intros Hr; apply IHe; assumption).
      * reflexivity.
      * destruct (valid_ref c); [|reflexivity].
        destruct (is_visited visited c); [reflexivity|].
        destruct (get_cell s c); try reflexivity.
        apply IHe; assumption.
      * (* EIf *)
        destruct (eval_expr fuel visited s e1) eqn:Ec; try congruence.
        -- rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ec.
           destruct z; apply IHe; assumption.
        -- (* EFVal: a non-zero float takes the then branch. *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ec.
           simpl in Hnf |- *.
           destruct (float_nonzero f) eqn:Ez;
             try rewrite Ez in Hnf;
             apply IHe; [exact Hle' | exact Hnf | exact Hle' | exact Hnf].
        -- (* EValS: any string is truthy. *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ec.
           apply IHe; assumption.
        -- (* EValB: dispatch on the literal bool. *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ec.
           destruct b; apply IHe; assumption.
        -- rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ec. reflexivity.
      * (* ENot *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* ESum *)
        apply IHwr; assumption.
      * (* EAvg *)
        destruct (orb (PrimInt63.ltb (cell_col_of c0) (cell_col_of c))
                      (PrimInt63.ltb (cell_row_of c0) (cell_row_of c))).
        -- reflexivity.
        -- destruct (Z.eqb _ 0%Z); [reflexivity|].
           destruct (walk_rows fuel _ _ _ _ _ _ _ _ _ _ _ _) eqn:Esr;
             try congruence;
             rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
             rewrite Esr; reflexivity.
      * (* ECount *)
        destruct (orb _ _); reflexivity.
      * (* EIfErr *)
        destruct (eval_expr fuel visited s e1) eqn:Ea.
        -- rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ea. reflexivity.
        -- (* EFVal: passthrough *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ea. reflexivity.
        -- (* EValS: passthrough *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ea. reflexivity.
        -- (* EValB: passthrough *)
           rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ea. reflexivity.
        -- rewrite (IHe e1 fuel' visited s Hle') by congruence.
           rewrite Ea.
           apply IHe; assumption.
        -- congruence.
      * (* EFloat *) reflexivity.
      * (* EStr *) reflexivity.
      * (* ELen *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* ESubstr *)
        rewrite (IHe e1 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e2 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e3 fuel' visited s Hle') by not_fuel_arg Hnf.
        reflexivity.
      * (* EBool *) reflexivity.
      * (* EBNot *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EBAnd *)
        destruct (eval_expr fuel visited s e1) eqn:Ea;
        destruct (eval_expr fuel visited s e2) eqn:Eb;
        try congruence;
        try (rewrite (IHe e1 fuel' visited s Hle') by congruence;
             rewrite (IHe e2 fuel' visited s Hle') by congruence;
             rewrite Ea, Eb; reflexivity).
      * (* EBOr *)
        destruct (eval_expr fuel visited s e1) eqn:Ea;
        destruct (eval_expr fuel visited s e2) eqn:Eb;
        try congruence;
        try (rewrite (IHe e1 fuel' visited s Hle') by congruence;
             rewrite (IHe e2 fuel' visited s Hle') by congruence;
             rewrite Ea, Eb; reflexivity).
      * (* EMin *)
        destruct (orb (PrimInt63.ltb (cell_col_of c0) (cell_col_of c))
                      (PrimInt63.ltb (cell_row_of c0) (cell_row_of c)));
          [reflexivity|].
        destruct (eval_at_ref fuel visited s
                              (mkRef (cell_col_of c) (cell_row_of c)))
          eqn:Eat; try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Eat;
          try reflexivity.
        apply IHwr; assumption.
      * (* EMax *)
        destruct (orb (PrimInt63.ltb (cell_col_of c0) (cell_col_of c))
                      (PrimInt63.ltb (cell_row_of c0) (cell_row_of c)));
          [reflexivity|].
        destruct (eval_at_ref fuel visited s
                              (mkRef (cell_col_of c) (cell_row_of c)))
          eqn:Eat; try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Eat;
          try reflexivity.
        apply IHwr; assumption.
      * (* ECountN *)
        apply IHwr; assumption.
      * (* ECountA *)
        apply IHwr; assumption.
      * (* ESumIf *)
        apply IHwr; assumption.
      * (* ECountIf *)
        apply IHwr; assumption.
      * (* EAvgIf *)
        destruct (walk_rows fuel WAggCnt _ _ _ _ _ _ _ _ _ _ _) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E1;
          try reflexivity.
        simpl.
        destruct (Z.eqb _ 0%Z); [reflexivity|].
        destruct (walk_rows fuel WAggSum _ _ _ _ _ _ _ _ _ _ _) eqn:E2;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E2;
          reflexivity.
      * (* EVarSamp *)
        destruct (walk_rows fuel WCountV _ _ _ _ _ _ _ _ _ _ _) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E1;
          try reflexivity.
        destruct (walk_rows fuel WSumN _ _ _ _ _ _ _ _ _ _ _) eqn:E2;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E2;
          try reflexivity.
        destruct (walk_rows fuel WSumSqN _ _ _ _ _ _ _ _ _ _ _) eqn:E3;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E3;
          reflexivity.
      * (* EVarPop *)
        destruct (walk_rows fuel WCountV _ _ _ _ _ _ _ _ _ _ _) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E1;
          try reflexivity.
        destruct (walk_rows fuel WSumN _ _ _ _ _ _ _ _ _ _ _) eqn:E2;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E2;
          try reflexivity.
        destruct (walk_rows fuel WSumSqN _ _ _ _ _ _ _ _ _ _ _) eqn:E3;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E3;
          reflexivity.
      * (* EStdevSamp *)
        unfold stdev_combine in Hnf.
        destruct (walk_rows fuel WCountV _ _ _ _ _ _ _ _ _ _ _) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E1;
          try reflexivity.
        destruct (walk_rows fuel WSumN _ _ _ _ _ _ _ _ _ _ _) eqn:E2;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E2;
          try reflexivity.
        destruct (walk_rows fuel WSumSqN _ _ _ _ _ _ _ _ _ _ _) eqn:E3;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E3;
          reflexivity.
      * (* EStdevPop *)
        unfold stdev_combine in Hnf.
        destruct (walk_rows fuel WCountV _ _ _ _ _ _ _ _ _ _ _) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E1;
          try reflexivity.
        destruct (walk_rows fuel WSumN _ _ _ _ _ _ _ _ _ _ _) eqn:E2;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E2;
          try reflexivity.
        destruct (walk_rows fuel WSumSqN _ _ _ _ _ _ _ _ _ _ _) eqn:E3;
          simpl in Hnf; try congruence;
          rewrite (IHwr _ _ _ _ _ _ _ _ _ _ _ _ _ Hle') by congruence;
          rewrite E3;
          reflexivity.
      * (* EUpper *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* ELower *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* ETrim *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EReplaceS *)
        rewrite (IHe e1 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e2 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e3 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e4 fuel' visited s Hle') by not_fuel_arg Hnf.
        reflexivity.
      * (* EMedian *)
        destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
      * (* EModeV *)
        destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
      * (* ERank *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity.
        destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
      * (* EPercentile *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity.
        destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
      * (* ENpvZ *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity.
        destruct (Z.ltb _ 1%Z); [reflexivity|].
        destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
      * (* EVLookup *)
        destruct (eval_expr fuel visited s e1) eqn:Ex;
          destruct (eval_expr fuel visited s e2) eqn:Ei;
          simpl in Hnf; try congruence;
          rewrite (IHe e1 fuel' visited s Hle') by congruence;
          rewrite (IHe e2 fuel' visited s Hle') by congruence;
          rewrite Ex, Ei;
          try reflexivity.
        destruct (orb _ _); [reflexivity|].
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          try reflexivity.
        destruct (eval_at_ref fuel visited s (mkRef _ _)) eqn:Er;
          try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Er; reflexivity.
      * (* EHLookup *)
        destruct (eval_expr fuel visited s e1) eqn:Ex;
          destruct (eval_expr fuel visited s e2) eqn:Ei;
          simpl in Hnf; try congruence;
          rewrite (IHe e1 fuel' visited s Hle') by congruence;
          rewrite (IHe e2 fuel' visited s Hle') by congruence;
          rewrite Ex, Ei;
          try reflexivity.
        destruct (orb _ _); [reflexivity|].
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          try reflexivity.
        destruct (eval_at_ref fuel visited s (mkRef _ _)) eqn:Er;
          try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Er; reflexivity.
      * (* EMatchV *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity.
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          reflexivity.
      * (* EIndex *)
        destruct (eval_expr fuel visited s e1) eqn:Ex;
          destruct (eval_expr fuel visited s e2) eqn:Ei;
          simpl in Hnf; try congruence;
          rewrite (IHe e1 fuel' visited s Hle') by congruence;
          rewrite (IHe e2 fuel' visited s Hle') by congruence;
          rewrite Ex, Ei;
          try reflexivity.
        destruct (orb _ _); [reflexivity|].
        destruct (eval_at_ref fuel visited s (mkRef _ _)) eqn:Er;
          try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Er; reflexivity.
      * (* EDate3 *)
        rewrite (IHe e1 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e2 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e3 fuel' visited s Hle') by not_fuel_arg Hnf.
        reflexivity.
      * (* EWeekdayF *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EVLookupA *)
        destruct (eval_expr fuel visited s e1) eqn:Ex;
          destruct (eval_expr fuel visited s e2) eqn:Ei;
          simpl in Hnf; try congruence;
          rewrite (IHe e1 fuel' visited s Hle') by congruence;
          rewrite (IHe e2 fuel' visited s Hle') by congruence;
          rewrite Ex, Ei;
          try reflexivity.
        destruct (orb _ _); [reflexivity|].
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          try reflexivity.
        destruct (eval_at_ref fuel visited s (mkRef _ _)) eqn:Er;
          try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Er; reflexivity.
      * (* EHLookupA *)
        destruct (eval_expr fuel visited s e1) eqn:Ex;
          destruct (eval_expr fuel visited s e2) eqn:Ei;
          simpl in Hnf; try congruence;
          rewrite (IHe e1 fuel' visited s Hle') by congruence;
          rewrite (IHe e2 fuel' visited s Hle') by congruence;
          rewrite Ex, Ei;
          try reflexivity.
        destruct (orb _ _); [reflexivity|].
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          try reflexivity.
        destruct (eval_at_ref fuel visited s (mkRef _ _)) eqn:Er;
          try congruence;
          rewrite (IHr _ fuel' visited s Hle') by congruence;
          rewrite Er; reflexivity.
      * (* EMatchA *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity.
        destruct (lookup_scan fuel _ _ _ visited s _ _ _ _ _ _ _ _)
          eqn:Eh;
          simpl in Hnf; try congruence;
          rewrite (IHls _ _ _ _ _ _ _ _ _ _ _ fuel' visited s Hle')
            by congruence;
          rewrite Eh;
          reflexivity.
      * (* EDatedif *)
        rewrite (IHe e1 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e2 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e3 fuel' visited s Hle') by not_fuel_arg Hnf.
        reflexivity.
      * (* ETodayF *) reflexivity.
      * (* ENowF *) reflexivity.
      * (* ERand *) reflexivity.
      * (* EToInt *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EToFloat *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EToStr *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EToBool *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* EToDate *)
        destruct (eval_expr fuel visited s e) eqn:Ea; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ea; reflexivity.
      * (* ETvm *)
        rewrite (IHe e1 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e2 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e3 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e4 fuel' visited s Hle') by not_fuel_arg Hnf.
        rewrite (IHe e5 fuel' visited s Hle') by not_fuel_arg Hnf.
        reflexivity.
      * (* EIrr *)
        destruct (eval_expr fuel visited s e) eqn:Ex;
          simpl in Hnf; try congruence;
          rewrite (IHe e fuel' visited s Hle') by congruence;
          rewrite Ex;
          try reflexivity;
          destruct (walk_list_rows fuel visited s _ _ _ _ nil) eqn:El;
          simpl in Hnf; try congruence;
          rewrite (IHlr _ _ _ _ _ fuel' visited s Hle') by congruence;
          rewrite El;
          reflexivity.
    + (* Eval_at_ref *)
      intros r fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in *.
      destruct (valid_ref r); [|reflexivity].
      destruct (is_visited visited r); [reflexivity|].
      destruct (get_cell s r); try reflexivity.
      apply IHe; assumption.
    + (* Walk_cols *)
      intros k op lit dc dr col hc row acc fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct (PrimInt63.ltb hc col); [reflexivity|].
      destruct k; simpl in Hnf; simpl.
      * (* WSum *)
        destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHr (mkRef col row) fuel' visited s Hle') by congruence;
          rewrite E1;
          simpl;
          first [ apply IHwc; assumption | reflexivity ].
      * (* WMin *)
        destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHr (mkRef col row) fuel' visited s Hle') by congruence;
          rewrite E1;
          simpl;
          first [ apply IHwc; assumption | reflexivity ].
      * (* WMax *)
        destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHr (mkRef col row) fuel' visited s Hle') by congruence;
          rewrite E1;
          simpl;
          first [ apply IHwc; assumption | reflexivity ].
      * (* WCountN: count_contrib consults the evaluation result only
           for formula cells; everywhere else conversion discards it,
           so the eval_at_ref rewrite is attempted but optional (it is
           unprovable exactly when the result is also ignored). *)
        destruct (get_cell s (mkRef col row)) eqn:Hc;
          destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
                 by congruence;
               rewrite E1);
          simpl; apply IHwc; assumption.
      * (* WCountA *)
        destruct (get_cell s (mkRef col row)) eqn:Hc;
          destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
                 by congruence;
               rewrite E1);
          simpl; apply IHwc; assumption.
      * (* WAggSum: the guard picks the second read's target *)
        destruct (andb (andb (PrimInt63.leb 0 (PrimInt63.add col dc))
                             (PrimInt63.ltb (PrimInt63.add col dc) NUM_COLS))
                       (andb (PrimInt63.leb 0 (PrimInt63.add row dr))
                             (PrimInt63.ltb (PrimInt63.add row dr) NUM_ROWS)))
          eqn:Eg.
        -- (* Guard ok: distinct criteria and sum reads *)
           destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
             simpl in Hnf; try congruence;
             rewrite (IHr (mkRef col row) fuel' visited s Hle')
               by congruence;
             rewrite E1;
             try (simpl; apply IHwc; assumption).
           (* EVal: expose the predicate with simpl first, then case
              on it — the matched branch forces the sum read. *)
           simpl.
           destruct (cmp_holds op z lit) eqn:Ec.
           ++ destruct (eval_at_ref fuel visited s
                          (mkRef (PrimInt63.add col dc)
                                 (PrimInt63.add row dr))) eqn:E2;
                simpl in Hnf; try congruence;
                rewrite (IHr _ fuel' visited s Hle') by congruence;
                rewrite E2;
                simpl; apply IHwc; assumption.
           ++ apply IHwc; assumption.
        -- (* Guard failed: the second read re-targets the criteria
              cell, so the one rewrite covers both occurrences *)
           destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
             simpl in Hnf; try congruence;
             rewrite (IHr (mkRef col row) fuel' visited s Hle')
               by congruence;
             rewrite E1;
             simpl;
             try (apply IHwc; assumption);
             destruct (cmp_holds _ _ _);
             simpl; apply IHwc; assumption.
      * (* WAggCnt: the second read re-targets the criteria cell *)
        destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          rewrite (IHr (mkRef col row) fuel' visited s Hle') by congruence;
          rewrite E1;
          simpl;
          try (apply IHwc; assumption);
          destruct (cmp_holds _ _ _);
          simpl; apply IHwc; assumption.
      * (* WCountV: the cell is consulted only to skip empties, so
           the eval_at_ref rewrite is attempted but optional. *)
        destruct (get_cell s (mkRef col row)) eqn:Hc;
          destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
                 by congruence;
               rewrite E1);
          simpl; apply IHwc; assumption.
      * (* WSumN *)
        destruct (get_cell s (mkRef col row)) eqn:Hc;
          destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
                 by congruence;
               rewrite E1);
          simpl; apply IHwc; assumption.
      * (* WSumSqN *)
        destruct (get_cell s (mkRef col row)) eqn:Hc;
          destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
          simpl in Hnf; try congruence;
          try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
                 by congruence;
               rewrite E1);
          simpl; apply IHwc; assumption.
    + (* Walk_rows *)
      intros k op lit dc dr lc hc row hr acc fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct (PrimInt63.ltb hr row); [reflexivity|].
      destruct (walk_cols fuel k op lit dc dr visited s lc hc row acc)
        eqn:Esc;
        try congruence;
        rewrite (IHwc k op lit dc dr lc hc row acc fuel' visited s Hle')
          by congruence;
        rewrite Esc;
        try reflexivity.
      apply IHwr; assumption.
    + (* Walk_list_cols *)
      intros col hc row acc fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct (PrimInt63.ltb hc col); [reflexivity|].
      (* List_cell_contrib consults the evaluation result only for
         non-empty cells; the rewrite is attempted but optional. *)
      destruct (get_cell s (mkRef col row)) eqn:Hc;
        destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
        simpl in Hnf; try congruence;
        try (rewrite (IHr (mkRef col row) fuel' visited s Hle')
               by congruence;
             rewrite E1);
        simpl; apply IHlc; assumption.
    + (* Walk_list_rows *)
      intros lc hc row hr acc fuel' visited s Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct (PrimInt63.ltb hr row); [reflexivity|].
      destruct (walk_list_cols fuel visited s lc hc row acc) eqn:Esc;
        try congruence;
        rewrite (IHlc lc hc row acc fuel' visited s Hle') by congruence;
        rewrite Esc;
        try reflexivity.
      apply IHlr; assumption.
    + (* Lookup_scan *)
      intros x dx dy col row hc hr step approx bs bv fuel' visited s
        Hle Hnf.
      destruct fuel' as [|fuel']; [lia|].
      assert (Hle' : fuel <= fuel') by lia.
      simpl in Hnf. simpl.
      destruct (orb _ _); [reflexivity|].
      destruct (eval_at_ref fuel visited s (mkRef col row)) eqn:E1;
        simpl in Hnf; try congruence;
        rewrite (IHr (mkRef col row) fuel' visited s Hle') by congruence;
        rewrite E1;
        simpl;
        try (apply IHls; assumption).
      (* EVal: approximate mode folds the best-so-far; exact mode's
         equality test decides hit vs continue. *)
      destruct approx.
      * destruct (andb _ _); apply IHls; assumption.
      * destruct (Z.eqb _ _); [reflexivity|].
        apply IHls; assumption.
Qed.

Theorem eval_fuel_monotone :
  forall fuel e fuel' visited s v,
    fuel <= fuel' ->
    eval_expr fuel visited s e = EVal v ->
    eval_expr fuel' visited s e = EVal v.
Proof.
  intros fuel e fuel' visited s v Hle Hev.
  rewrite (proj1 (fuel_monotone_all fuel) e fuel' visited s Hle)
    by (rewrite Hev; congruence).
  exact Hev.
Qed.

Theorem eval_fuel_monotone_err :
  forall fuel e fuel' visited s,
    fuel <= fuel' ->
    eval_expr fuel visited s e = EErr ->
    eval_expr fuel' visited s e = EErr.
Proof.
  intros fuel e fuel' visited s Hle Hev.
  rewrite (proj1 (fuel_monotone_all fuel) e fuel' visited s Hle)
    by (rewrite Hev; congruence).
  exact Hev.
Qed.

Theorem eval_at_ref_fuel_monotone :
  forall fuel r fuel' visited s v,
    fuel <= fuel' ->
    eval_at_ref fuel visited s r = EVal v ->
    eval_at_ref fuel' visited s r = EVal v.
Proof.
  intros fuel r fuel' visited s v Hle Hev.
  rewrite (proj1 (proj2 (fuel_monotone_all fuel)) r fuel' visited s Hle)
    by (rewrite Hev; congruence).
  exact Hev.
Qed.

Theorem walk_cols_fuel_monotone :
  forall fuel k op lit dc dr col hc row acc fuel' visited s v,
    fuel <= fuel' ->
    walk_cols fuel k op lit dc dr visited s col hc row acc = EVal v ->
    walk_cols fuel' k op lit dc dr visited s col hc row acc = EVal v.
Proof.
  intros fuel k op lit dc dr col hc row acc fuel' visited s v Hle Hev.
  rewrite (proj1 (proj2 (proj2 (fuel_monotone_all fuel)))
             k op lit dc dr col hc row acc fuel' visited s Hle)
    by (rewrite Hev; congruence).
  exact Hev.
Qed.

Theorem walk_rows_fuel_monotone :
  forall fuel k op lit dc dr lc hc row hr acc fuel' visited s v,
    fuel <= fuel' ->
    walk_rows fuel k op lit dc dr visited s lc hc row hr acc = EVal v ->
    walk_rows fuel' k op lit dc dr visited s lc hc row hr acc = EVal v.
Proof.
  intros fuel k op lit dc dr lc hc row hr acc fuel' visited s v Hle Hev.
  rewrite (proj1 (proj2 (proj2 (proj2 (fuel_monotone_all fuel))))
             k op lit dc dr lc hc row hr acc fuel' visited s Hle)
    by (rewrite Hev; congruence).
  exact Hev.
Qed.

(* --- Algebraic identities over compound trees -------------------- *)

Lemma eval_add_assoc_tree :
  forall fuel visited s a b c va vb vc,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr fuel visited s c = EVal vc ->
    eval_expr (S (S fuel)) visited s (EAdd (EAdd a b) c)
    = eval_expr (S (S fuel)) visited s (EAdd a (EAdd b c)).
Proof.
  intros fuel visited s a b c va vb vc Ha Hb Hc.
  assert (Hle : (fuel <= S fuel)%nat) by lia.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Ha) as Ha'.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hc) as Hc'.
  pose proof (eval_expr_compositional_add fuel visited s a b va vb Ha Hb) as Hab.
  pose proof (eval_expr_compositional_add fuel visited s b c vb vc Hb Hc) as Hbc.
  rewrite (eval_expr_compositional_add (S fuel) visited s (EAdd a b) c
             (Z.add va vb) vc Hab Hc').
  rewrite (eval_expr_compositional_add (S fuel) visited s a (EAdd b c)
             va (Z.add vb vc) Ha' Hbc).
  f_equal. lia.
Qed.

Lemma eval_mul_assoc_tree :
  forall fuel visited s a b c va vb vc,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr fuel visited s c = EVal vc ->
    eval_expr (S (S fuel)) visited s (EMul (EMul a b) c)
    = eval_expr (S (S fuel)) visited s (EMul a (EMul b c)).
Proof.
  intros fuel visited s a b c va vb vc Ha Hb Hc.
  assert (Hle : (fuel <= S fuel)%nat) by lia.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Ha) as Ha'.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hc) as Hc'.
  pose proof (eval_expr_compositional_mul fuel visited s a b va vb Ha Hb) as Hab.
  pose proof (eval_expr_compositional_mul fuel visited s b c vb vc Hb Hc) as Hbc.
  rewrite (eval_expr_compositional_mul (S fuel) visited s (EMul a b) c
             (Z.mul va vb) vc Hab Hc').
  rewrite (eval_expr_compositional_mul (S fuel) visited s a (EMul b c)
             va (Z.mul vb vc) Ha' Hbc).
  f_equal. lia.
Qed.

Lemma eval_mul_distr_l_tree :
  forall fuel visited s a b c va vb vc,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr fuel visited s c = EVal vc ->
    eval_expr (S (S fuel)) visited s (EMul a (EAdd b c))
    = eval_expr (S (S (S fuel))) visited s
        (EAdd (EMul a b) (EMul a c)).
Proof.
  intros fuel visited s a b c va vb vc Ha Hb Hc.
  assert (Hle : (fuel <= S fuel)%nat) by lia.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Ha) as Ha1.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hb) as Hb1.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hc) as Hc1.
  pose proof (eval_expr_compositional_add fuel visited s b c vb vc Hb Hc) as Hbc.
  pose proof (eval_expr_compositional_mul (S fuel) visited s a (EAdd b c)
                va (Z.add vb vc) Ha1 Hbc) as Hlhs.
  pose proof (eval_expr_compositional_mul (S fuel) visited s a b
                va vb Ha1 Hb1) as Hab.
  pose proof (eval_expr_compositional_mul (S fuel) visited s a c
                va vc Ha1 Hc1) as Hac.
  pose proof (eval_expr_compositional_add (S (S fuel)) visited s
                (EMul a b) (EMul a c) (Z.mul va vb) (Z.mul va vc)
                Hab Hac) as Hrhs.
  rewrite Hlhs, Hrhs. f_equal. lia.
Qed.

Lemma eval_mul_distr_r_tree :
  forall fuel visited s a b c va vb vc,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr fuel visited s c = EVal vc ->
    eval_expr (S (S fuel)) visited s (EMul (EAdd a b) c)
    = eval_expr (S (S (S fuel))) visited s
        (EAdd (EMul a c) (EMul b c)).
Proof.
  intros fuel visited s a b c va vb vc Ha Hb Hc.
  assert (Hle : (fuel <= S fuel)%nat) by lia.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Ha) as Ha1.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hb) as Hb1.
  pose proof (eval_fuel_monotone _ _ _ _ _ _ Hle Hc) as Hc1.
  pose proof (eval_expr_compositional_add fuel visited s a b va vb Ha Hb) as Hab.
  pose proof (eval_expr_compositional_mul (S fuel) visited s (EAdd a b) c
                (Z.add va vb) vc Hab Hc1) as Hlhs.
  pose proof (eval_expr_compositional_mul (S fuel) visited s a c
                va vc Ha1 Hc1) as Hac.
  pose proof (eval_expr_compositional_mul (S fuel) visited s b c
                vb vc Hb1 Hc1) as Hbc.
  pose proof (eval_expr_compositional_add (S (S fuel)) visited s
                (EMul a c) (EMul b c) (Z.mul va vc) (Z.mul vb vc)
                Hac Hbc) as Hrhs.
  rewrite Hlhs, Hrhs. f_equal. lia.
Qed.
