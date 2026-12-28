import GMP.Near.Union.Stack

/-!
# Decoding a single scalar search instruction

A header holds the current event, two Boolean flags, the one
cache write possibly needed on a close, and the three cells
possibly appended on a visit. It has fixed width.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Context := Graph × Call
abbrev Local (E : Type) := E × Cache
abbrev Machine (E : Type) := (Local E × Buffer) × ℕ × ℕ
abbrev Input (E : Type) := Context × Machine E
abbrev Header := Record × Bool × Bool × (ℕ × ℕ) × ℕ × Three
abbrev Request (E : Type) := Input E × Header

variable {E : Type}

def same (b : Backend E) (v : E × ℕ × ℕ) := (b.same v).1

def bypass (b : Backend E) (v : E × ℕ × ℕ) :=
  let a := v.2.1
  let d := v.2.2
  let t := a-1
  decide (a = 1) || (decide (1 < a) && decide (0 < d) && same b (v.1,t,d))

def instruction (b : Backend E) (v : Input E) : Header :=
  let g := v.1.1
  let l := v.1.2.1
  let d := v.1.2.2.2
  let m := v.2
  let top := peek m.1.2 m.2.1
  let u := top.2.2
  let addr := address g l u
  let value := load m.1.1.2 addr
  let n := m.1.2.size
  let skip := decide (u = 0) || bypass b (m.1.1.1,value,d)
  (top,skip,decide (top.1 = 0),(addr,advance d value),n+3,tasks g u top.1 n)

def sameFormula (b : Backend E) : Formula Bit (same b) := Formula.lift b.checkedSame

def bypassFormula (b : Backend E) : Formula Bit (bypass b) := by
  fixed_formula [sameFormula b]

def instructionFormula (b : Backend E) : Formula Bit (instruction b) := by
  fixed_formula [bypassFormula b]

variable {b : Backend E} {W : World E} {e : E} {C t d l u : ℕ} {a : Cache}

theorem bypass_iff (h : Laws b W C) (valid : W.valid e) (hd : d ≤ W.references)
    (ht : t ≤ W.references+1) :
    bypass b (e,t,d) = true ↔ Blocked W d t := by
  simp only [bypass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,same,Blocked]
  apply or_congr_right
  constructor
  · rintro ⟨⟨big,pos⟩,eq⟩
    exact ⟨big,pos,(h.same _ valid _ _ (by omega) hd (by omega) pos).mp eq⟩
  rintro ⟨big,pos,eq⟩
  exact ⟨⟨big,pos⟩,(h.same _ valid _ _ (by omega) hd (by omega) pos).mpr eq⟩

theorem skip_iff (h : Laws b W C) (valid : W.valid e) (hd : d ≤ W.references)
    (s : Stored W a) (hl : l < W.copies) (hu : Valid (count W.g) u) :
    (decide (u = 0) || bypass b (e,tag W.g a l u,d)) = true ↔
      Blocked W d (tag W.g a l u) := by
  have ne : u ≠ 0 := Nat.ne_of_gt hu.1
  rw [Bool.or_eq_true,decide_eq_true_eq,or_iff_right ne]
  exact bypass_iff h valid hd (s.ok _ hl _ hu).ref

end GMP.Near.Union
