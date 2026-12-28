import GMP.Near.Index.Solved
import GMP.Near.Tiny.Columns

/-!
# Raw tour parity from scalar comparisons

The edge index uses 32 comparisons per endpoint. The same
comparisons may be repeated in the representative index.
-/

namespace GMP.Near.Filter

open GMP.Near.Fixed GMP.Queries.Digit GMP.Near.Bins

abbrev Query := Bool × Short.Columns
abbrev Point := Radix.Key × Query

def coordinate (r : Radix.Key) (i : ℕ) := axis r (i%4)
def threshold (q : Query) (i : ℕ) := Tiny.limit q.1 (Tiny.col q.2 (i/4))
def cmp (x : Point) (i : ℕ) := decide (coordinate x.1 i < threshold x.2 i)

def cmpFormula : Formula Bit (fun v : Point × ℕ => cmp v.1 v.2) := by fixed_formula

def scan : (n : ℕ) → Formula Bit (fun x : Point => Tiny.parity (cmp x) n)
  | 0 => Formula.pure .bit (.lit .bit false)
  | n+1 =>
    let b := Formula.focus (h := fun x : Point => (x,n)) (.pair .arg (.lit .index n)) cmpFormula
    (b.pair (scan n)).comp (h := fun y : Bool × Bool => if y.1 then !y.2 else y.2)
      (by fixed_formula)

def raw (x : Point) := Short.rawBit x.2.1 x.1 x.2.2

theorem correct (x : Point) : Tiny.ThirtyTwo (cmp x) x.2.1 x.1 x.2.2 := by
  constructor
  intro i _ j hj
  simp only [cmp,coordinate,threshold,show (i*4+j)%4 = j by omega,
    show (i*4+j)/4 = i by omega]

def rawFormula : Formula Bit raw :=
  ⟨(scan 32).run,(scan 32).check,fun x => ((scan 32).value x).trans (correct x).result⟩

def Aligned (q : Query) (r u : Radix.Key) :=
  ∀ i < 32, coordinate r i < threshold q i ↔ coordinate u i < threshold q i

theorem Aligned.same {q : Query} {r u : Radix.Key} (h : Aligned q r u) :
    raw (r,q) = raw (u,q) := by
  have b : Tiny.ThirtyTwo (cmp (r,q)) q.1 u q.2 := by
    constructor
    intro i hi j hj
    have eq : cmp (r,q) (i*4+j) = cmp (u,q) (i*4+j) :=
      decide_eq_decide.mpr (h _ (by omega))
    exact eq.trans ((correct (u,q)).cmp i hi j hj)
  exact (correct (r,q)).result.symm.trans b.result

end GMP.Near.Filter
