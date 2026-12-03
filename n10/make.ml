(* ========================================================================= *)
(* Build of  |- square_packing_side 10 = &3 + sqrt(&2) / &2.                 *)
(* Start HOL Light in the project root, then   loadt "n10/make.ml";;         *)
(* The statement proved, and what its constants mean: n10/statement.ml.     *)
(* The untrusted search (n10/claims.py) needs Python 3 with NumPy and SciPy  *)
(* ($SQ_PYTHON, or .venv/bin/python, or python3).                            *)
(* ========================================================================= *)
needs "n10/square10.ml";;
PACKS_10;;
SQUARE_PACKING_SIDE_10;;
axioms();;
loadt "n10/statement.ml";;
