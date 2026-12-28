import GMP.Near.Tiny.Reject

/-!
# Reading a current color and a stable reference

These tests have a fixed checked expression per access procedure.
Only original rows belonging to the site need their semantic laws.
-/

namespace GMP.Near.Tiny

open GMP.Near.Fixed GMP.Queries.Digit

variable {E : Type}

def permits (a : Bins.Access E) (v : E × ℕ × ℕ) :=
  decide (v.2.2 = 0) ||
    !decide (a.palette.row.value (v.1,v.2.1+1) = a.palette.ref.value (v.1,v.2.2))

def permitFormula (a : Bins.Access E) : Formula Bit (permits a) := by
  let i : Formula Bit (fun z : E × ℕ × ℕ => z.2.1+1) := by fixed_formula
  let r := i.save (Formula.focus (h := fun v : (E × ℕ × ℕ) × ℕ => (v.1.1,v.2))
    (by certify_cost) a.palette.row.formula)
  let k := Formula.focus (h := fun v : E × ℕ × ℕ => (v.1,v.2.2))
    (by certify_cost) a.palette.ref.formula
  let zero : Formula Bit (fun z : E × ℕ × ℕ => decide (z.2.2 = 0)) := by fixed_formula
  exact zero.or (r.eq k).neg

structure Reads (a : Site) (S : Bins.Snapshot E) (b : Bins.Access E) (e : E)
    (ref : ℕ) : Prop where
  live : ∀ i < a.length, Bins.alive b (e,a.row i) = true ↔ S.active (a.row i)
  permits : ∀ i < a.length, Tiny.permits b (e,a.row i,ref) = true ↔
    ref = 0 ∨ S.color (a.row i) ≠ S.key ref

variable {S : Bins.Snapshot E} {b : Bins.Access E} {e : E} {ref k : ℕ} {x : Slots}
    {y : Bins.Feed} {z : Bins.Depot}

def site (x : Slots) : Site := ⟨x.1.1,x.1.2.1.1.2,x.2⟩

theorem Known.reads (h : Known k y z x) (ok : Bins.Honors (z,x.1.2.2) S b)
    (valid : S.valid e) (bound : ref ≤ S.references) :
    Reads (site x) S b e ref := by
  constructor
  · intro i hi
    have lt := (Short.occurrence h.chart.stock h.owner (hi.trans_le (h.chart.limit h.owner))).1
    simp only [Site.row,site,h.chart.label h.owner hi]
    exact ok.active e valid _ lt
  intro i hi
  have lt := (Short.occurrence h.chart.stock h.owner (hi.trans_le (h.chart.limit h.owner))).1
  by_cases eq : ref = 0
  · simp [permits,eq]
  have value := ok.color e valid _ lt
  have key := ok.key e valid ref (Nat.pos_of_ne_zero eq) bound
  simp only [Site.row,site,h.chart.label h.owner hi,permits,Prefix.Reader.value]
  simp [value,key]

end GMP.Near.Tiny
