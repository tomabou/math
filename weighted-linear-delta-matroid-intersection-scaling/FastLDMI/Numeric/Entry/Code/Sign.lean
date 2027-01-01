import FastLDMI.Numeric.Entry.Code.Blocks
import FastLDMI.Numeric.Entry.Sign

/-!
# Costed first-entry program
-/

open Sum LDMI

namespace FastLDMI.Numeric.Entry.Code

open Expr

variable {A B C T K : Type} [Field K] {m i : ℕ}

def point (A : Type) (k : Key T) (h : 0 < m) :
    Expr K (fun _ : A => Sign.point T (⟨0,h⟩ : Fin m)) := by
  let j := here (K:=K) (A × Fin m)
  have single : Expr K (fun _ : A => ({(⟨0,h⟩ : Fin m)} : Mask m)) := by
    refine .correct (.mask (j.r.eq (.atom (.first h)) (.ix m))) ?_
    intro
    ext
    simp
  have empty : Expr K (fun _ : A => (∅ : Mask m)) := by
    refine .correct (.mask (m:=m) (.atom (.bit false))) ?_
    intro
    ext
    simp
  exact .tree single empty (.table (.ix m) (.atom (.first h)))
    (.table (.ix m) (.atom (.first h))) (.table (.ix m) (.atom (.bit false)))
    (.table (.ix m) (.table (.ix m) (.atom (.bit false)))) (.table k (.atom (.first h)))
    (.table (.ix m) (.atom .natZero))

namespace First

abbrev M (i : ℕ) (K : Type) := Mat (Axes (Fin (2*i)) (Fin i)) K
abbrev Input (i : ℕ) (K : Type) := Scaling.Arg (M i K) i
abbrev Term (m i : ℕ) := Sign.Enlarged (Fin m) (Fin (2*i))
abbrev Cell (m i : ℕ) := Axes (Term m i) (Fin i)

/-- Only two tag inspections and rewrapping are needed to separate
the original matrix and the padded block. -/
def route (m i : ℕ) : Expr K (Sign.route (V:=Fin m) (T:=Fin (2*i)) (I:=Fin i)) := by
  let x := here (K:=K) (Cell m i)
  refine .correct (.dispatch x
    (.dispatch (here _) (.atom .l) (inR (inL (here _)))) (inR (.atom .r))) ?_
  rintro ((_|_)|_) <;> rfl

def cells (m i : ℕ) :
    Scalar (fun x : Input i K => fun a b : Cell m i =>
      blocks (Entry.unitPair (Fin m) K) x.1 (Sign.route a) (Sign.route b)) :=
  Scalar.change (Scalar.block (Scalar.unitPair _ m)
    (Scalar.read (M:=fun x : Input i K => x.1) (.atom .left))) (route m i)

def prices (m i : ℕ) :
    Column K (fun x : Input i K => Sign.assign (V:=Fin m) (T:=Fin (2*i)) x.2.1 x.2.2) := by
  let x := here (K:=K) (Input i K × Cell m i)
  let l := x.l.r.l.useLeft (Term m i) |>.useLeft (Fin (2*i))
  let fee := x.l.r.r.useLeft (Fin i ⊕ Fin i) |>.useLeft (Fin i)
  let idx := here (K:=K) (((Input i K × Cell m i) × (Fin i ⊕ Fin i)) × Fin i)
  let half := (fee.get idx.r).seq (.atom .halve)
  refine .correct (.either x.r
    (.either (here _).r (.const 0) ((Expr.const 2).times ((Expr.const 1).plus l)))
    (.either (here _).r half half)) ?_
  rintro ⟨x,(_|_)|(_|_)⟩ <;> rfl

def result (h : 0 < m) (x : Input i K) :=
  (Sign.start (⟨0,h⟩ : Fin m) x.1 x.2.1 x.2.2).rename (forSign m i)

def cell (m i : ℕ) :
    Scalar (fun x : Input i K => fun a b =>
      blocks (Entry.unitPair (Fin m) K) x.1
        (Sign.route (Initial.relabel (forSign m i) a))
        (Sign.route (Initial.relabel (forSign m i) b))) := by
  let idx := relabel (C:=Fin i) (signing (K:=K) m i)
  let p := Scalar.change (cells m i) idx
  exact p

def price (m i : ℕ) :
    Column K (fun x : Input i K => fun a =>
      Sign.assign (V:=Fin m) x.2.1 x.2.2 (Initial.relabel (forSign m i) a)) := by
  let idx := relabel (C:=Fin i) (signing (K:=K) m i)
  let p := Column.change (prices m i) idx
  exact p

def program (K : Type) [Field K] (i : ℕ) (h : 0 < m) :
    Expr K (@result K _ m i h) :=
  let k := indices (width m i) i
  .initial (point _ (.ix (width m i)) h) (.table (.ix i) (.atom (.first h)))
    (Scalar.matrix (cell m i) k) (Column.table (price m i) k)

end First
end FastLDMI.Numeric.Entry.Code
