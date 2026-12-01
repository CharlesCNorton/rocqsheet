(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* The formula functions as the Insert Function dialog and the formula
   bar's suggestions offer them: each function's name, its arguments,
   what it gives and an example call, the suggestions for a name being
   typed, and the edit that opens a call of one in the formula bar. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
Import ListNotations.

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* Name, arguments, description and an example formula (without its
   "=") of every function the parser reads.  A range is written A1:C5,
   a condition >n, <n or =n against an integer, and brackets mark an
   optional argument. *)
Definition functions
  : list (PrimString.string * PrimString.string * PrimString.string
          * PrimString.string) :=
  [ ("AND", "a, b", "1 when both are true (nonzero), else 0",
     "AND(A1>0, B1>0)");
    ("AVERAGEIF", "range, condition, first",
     "Average of the cells at first's offset from the cells of range that meet the condition",
     "AVERAGEIF(A1:A9, >0, B1)");
    ("AVG", "range", "Average of the numbers in range, rounded down",
     "AVG(A1:A9)");
    ("BAND", "a, b", "TRUE when both TRUE/FALSE values are TRUE",
     "BAND(TRUE, FALSE)");
    ("BNOT", "a", "The opposite of a TRUE/FALSE value", "BNOT(TRUE)");
    ("BOR", "a, b", "TRUE when either TRUE/FALSE value is TRUE",
     "BOR(TRUE, FALSE)");
    ("CONCAT", "a, b", "The two texts joined", "CONCAT(A1, B1)");
    ("COUNT", "range", "Number of cells of range holding numbers",
     "COUNT(A1:A9)");
    ("COUNTA", "range", "Number of non-empty cells of range",
     "COUNTA(A1:A9)");
    ("COUNTIF", "range, condition",
     "Number of cells of range that meet the condition",
     "COUNTIF(A1:A9, >0)");
    ("DATE", "year, month, day",
     "The date, carrying months past 12 and clamping the day",
     "DATE(2026, 12, 1)");
    ("DATEDIF", "start, end, unit",
     "Whole days (unit 0), months (1) or years (2) from start to end",
     "DATEDIF(A1, B1, 2)");
    ("EDATE", "date, months", "The date the given number of months later",
     "EDATE(A1, 3)");
    ("EOMONTH", "date, months",
     "The last day of the month the given number of months later",
     "EOMONTH(A1, 0)");
    ("FADD", "a, b", "Sum of two floats", "FADD(1.5, 2.25)");
    ("FDIV", "a, b", "Quotient of two floats", "FDIV(1.0, 3.0)");
    ("FIND", "needle, text",
     "1-based character position of needle in text, an error when absent",
     "FIND(A1, B1)");
    ("FMUL", "a, b", "Product of two floats", "FMUL(1.5, 2.0)");
    ("FSUB", "a, b", "Difference of two floats", "FSUB(2.5, 1.0)");
    ("FV", "rate, periods, payment[, present, type]",
     "Future value of equal payments over whole periods at a fixed rate; type 1 pays at the start of each period",
     "FV(0.05, 10, -100)");
    ("HLOOKUP", "x, range, row[, approx]",
     "The cell in row of range below the first-row match for x; approx 1 takes the largest value not above x",
     "HLOOKUP(5, A1:F3, 2)");
    ("IF", "condition, then, else",
     "then when the condition is true (nonzero), else else",
     "IF(A1>0, 1, -1)");
    ("IFERROR", "value, fallback", "value, or fallback when value is an error",
     "IFERROR(A1/B1, 0)");
    ("IFS", "condition1, value1, ..., default",
     "The value of the first true condition, else default",
     "IFS(A1>9, 2, A1>0, 1, 0)");
    ("INDEX", "range, row, column",
     "The cell at the 1-based row and column of range",
     "INDEX(A1:C9, 2, 3)");
    ("IRR", "range[, guess]",
     "The rate at which the cashflows of range, row by row, have a net present value of zero",
     "IRR(A1:A5)");
    ("LEN", "text", "Number of characters in the text", "LEN(A1)");
    ("LOWER", "text", "The text in lower case", "LOWER(A1)");
    ("MATCH", "x, range[, type]",
     "1-based position of x down the first column of range; type 1 takes the largest value not above x",
     "MATCH(5, A1:A9)");
    ("MAX", "range", "Largest number in range", "MAX(A1:A9)");
    ("MEDIAN", "range", "Median of the numbers in range", "MEDIAN(A1:A9)");
    ("MIN", "range", "Smallest number in range", "MIN(A1:A9)");
    ("MODE", "range", "Most frequent number in range", "MODE(A1:A9)");
    ("NOT", "x", "1 when x is false (zero), else 0", "NOT(A1>0)");
    ("NOW", "", "Seconds since 1970-01-01 UTC", "NOW()");
    ("NPV", "d, range",
     "Sum of the i-th cashflow of range divided by d^i, for an integer d of 1 or more",
     "NPV(2, A1:A9)");
    ("OR", "a, b", "1 when either is true (nonzero), else 0",
     "OR(A1>0, B1>0)");
    ("PERCENTILE", "range, k",
     "Nearest-rank k-th percentile of range, k from 0 to 100",
     "PERCENTILE(A1:A9, 90)");
    ("PMT", "rate, periods, present[, future, type]",
     "The payment each period that takes present to future over whole periods at a fixed rate",
     "PMT(0.05, 10, 1000)");
    ("PV", "rate, periods, payment[, future, type]",
     "Present value of equal payments over whole periods at a fixed rate",
     "PV(0.05, 10, -100)");
    ("RAND", "", "A float in [0, 1), drawn when the cell is committed",
     "RAND()");
    ("RANDBETWEEN", "lo, hi",
     "An integer from lo to hi, drawn when the cell is committed",
     "RANDBETWEEN(1, 6)");
    ("RANGE_SIZE", "range", "Number of cells in range",
     "RANGE_SIZE(A1:C9)");
    ("RANK", "x, range", "Rank of x among the numbers of range, largest first",
     "RANK(A1, A1:A9)");
    ("REPLACE", "text, start, count, new",
     "text with count characters from the 1-based start replaced by new",
     "REPLACE(A1, 2, 3, B1)");
    ("STDEV", "range", "Sample standard deviation of range", "STDEV(A1:A9)");
    ("STDEVP", "range", "Population standard deviation of range",
     "STDEVP(A1:A9)");
    ("SUBSTR", "text, start, length",
     "length characters of text from the 0-based start",
     "SUBSTR(A1, 1, 3)");
    ("SUM", "range", "Sum of the numbers in range", "SUM(A1:A9)");
    ("SUMIF", "range, condition, first",
     "Sum of the cells at first's offset from the cells of range that meet the condition",
     "SUMIF(A1:A9, >0, B1)");
    ("SWITCH", "value, case1, result1, ..., default",
     "The result of the first case equal to value, else default",
     "SWITCH(A1, 1, 10, 2, 20, 0)");
    ("TODAY", "", "Today's date", "TODAY()");
    ("TO_BOOL", "x", "x as TRUE or FALSE", "TO_BOOL(1)");
    ("TO_DATE", "x", "x as a date", "TO_DATE(20000)");
    ("TO_FLOAT", "x", "x as a float", "TO_FLOAT(3)");
    ("TO_INT", "x", "x as an integer", "TO_INT(3.7)");
    ("TO_STR", "x", "x as text", "TO_STR(42)");
    ("TRIM", "text", "The text without leading and trailing spaces",
     "TRIM(A1)");
    ("UPPER", "text", "The text in upper case", "UPPER(A1)");
    ("VAR", "range", "Sample variance of range", "VAR(A1:A9)");
    ("VARP", "range", "Population variance of range", "VARP(A1:A9)");
    ("VLOOKUP", "x, range, column[, approx]",
     "The cell in column of range beside the first-column match for x; approx 1 takes the largest value not above x",
     "VLOOKUP(5, A1:C9, 2)");
    ("WEEKDAY", "date", "ISO day of the week, 1 for Monday",
     "WEEKDAY(TODAY())") ].

Definition tab_char : PrimString.string := PrimString.make 1 9.
Definition newline_char : PrimString.string := PrimString.make 1 10.

(* A function's call as the dialog shows it: NAME(arguments). *)
Definition call_text (name args : PrimString.string) : PrimString.string :=
  PrimString.cat name (PrimString.cat "(" (PrimString.cat args ")")).

(* One line per function for the Insert Function dialog: its call, its
   description and its example, separated by tabs. *)
Fixpoint catalogue_lines
    (fs : list (PrimString.string * PrimString.string * PrimString.string
                * PrimString.string))
  : PrimString.string :=
  match fs with
  | nil => ""
  | (n, a, d, e) :: rest =>
    PrimString.cat (call_text n a)
      (PrimString.cat tab_char
        (PrimString.cat d
          (PrimString.cat tab_char
            (PrimString.cat e
              (PrimString.cat newline_char (catalogue_lines rest))))))
  end.

Definition catalogue : PrimString.string := catalogue_lines functions.

(* The byte [c] with a-z raised to A-Z. *)
Definition upper_byte (c : int) : int :=
  if andb (PrimInt63.leb 97 c) (PrimInt63.leb c 122)
  then PrimInt63.sub c 32 else c.

(* Whether the bytes of [prefix], [len] long, from [i] on, raised to
   upper case, match those of [name], over at most [fuel] bytes. *)
Fixpoint prefix_from (name prefix : PrimString.string) (len i : int)
    (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.leb len i then true
    else andb (PrimInt63.eqb (upper_byte (PrimString.get prefix i))
                             (PrimString.get name i))
              (prefix_from name prefix len (PrimInt63.add i 1) fuel')
  end.

(* Whether the upper-case [name] begins with [prefix] in either case;
   a prefix is compared over its first 32 bytes, longer than any
   function's name. *)
Definition starts_with (name prefix : PrimString.string) : bool :=
  andb (PrimInt63.leb (PrimString.length prefix) (PrimString.length name))
       (prefix_from name prefix (PrimString.length prefix) 0 32).

(* The calls of the first [k] functions of [fs] whose names begin with
   [prefix], one per line. *)
Fixpoint matching_calls
    (fs : list (PrimString.string * PrimString.string * PrimString.string
                * PrimString.string))
    (prefix : PrimString.string) (k : nat) : PrimString.string :=
  match fs with
  | nil => ""
  | (n, a, _, _) :: rest =>
    if starts_with n prefix then
      match k with
      | O => ""
      | S k' =>
        PrimString.cat (call_text n a)
          (PrimString.cat newline_char (matching_calls rest prefix k'))
      end
    else matching_calls rest prefix k
  end.

(* The formula bar's suggestions for the name being typed: the calls of
   the functions whose names begin with [word] in either case, at most
   eight, one per line; none for an empty word. *)
Definition completions (word : PrimString.string) : PrimString.string :=
  if PrimInt63.eqb (PrimString.length word) 0 then ""
  else matching_calls functions word 8.

Lemma completions_vlookup :
  completions "vl"
  = PrimString.cat "VLOOKUP(x, range, column[, approx])" newline_char.
Proof. vm_compute. reflexivity. Qed.

Lemma completions_empty_word : completions "" = "".
Proof. vm_compute. reflexivity. Qed.

Lemma completions_none : completions "QQ" = "".
Proof. vm_compute. reflexivity. Qed.

Lemma completions_in_order :
  completions "Co"
  = PrimString.cat "CONCAT(a, b)"
      (PrimString.cat newline_char
        (PrimString.cat "COUNT(range)"
          (PrimString.cat newline_char
            (PrimString.cat "COUNTA(range)"
              (PrimString.cat newline_char
                (PrimString.cat "COUNTIF(range, condition)" newline_char)))))).
Proof. vm_compute. reflexivity. Qed.

Lemma matching_calls_capped :
  matching_calls functions "CO" 2
  = PrimString.cat "CONCAT(a, b)"
      (PrimString.cat newline_char (PrimString.cat "COUNT(range)" newline_char)).
Proof. vm_compute. reflexivity. Qed.

(* The formula-bar text [txt] with a call of [name] opened at byte
   [pos], clamped to the formula after its "=", and the place just past
   the opening parenthesis.  Text that is not a formula gives way to a
   formula holding the call alone. *)
Definition insert_call (txt : PrimString.string) (pos : int)
    (name : PrimString.string) : PrimString.string * int :=
  let call := PrimString.cat name "(" in
  let n := PrimString.length txt in
  if orb (PrimInt63.eqb n 0) (negb (PrimInt63.eqb (PrimString.get txt 0) 61))
  then (PrimString.cat "=" call, PrimInt63.add (PrimString.length call) 1)
  else
    let p := if PrimInt63.ltb pos 1 then 1
             else if PrimInt63.ltb n pos then n
             else pos in
    (PrimString.cat (PrimString.sub txt 0 p)
       (PrimString.cat call (PrimString.sub txt p (PrimInt63.sub n p))),
     PrimInt63.add p (PrimString.length call)).

Lemma insert_call_empty : insert_call "" 0 "SUM" = ("=SUM(", 5).
Proof. vm_compute. reflexivity. Qed.

Lemma insert_call_at_cursor : insert_call "=1+" 3 "SUM" = ("=1+SUM(", 7).
Proof. vm_compute. reflexivity. Qed.

Lemma insert_call_before_text : insert_call "=A1" 1 "MAX" = ("=MAX(A1", 5).
Proof. vm_compute. reflexivity. Qed.

Lemma insert_call_clamped : insert_call "=1+" 99 "SUM" = ("=1+SUM(", 7).
Proof. vm_compute. reflexivity. Qed.

Lemma insert_call_replaces_value : insert_call "42" 2 "SUM" = ("=SUM(", 5).
Proof. vm_compute. reflexivity. Qed.

Lemma catalogue_starts_with_and :
  PrimString.sub catalogue 0 7 = "AND(a, ".
Proof. vm_compute. reflexivity. Qed.
