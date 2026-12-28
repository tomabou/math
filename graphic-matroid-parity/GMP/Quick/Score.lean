import GMP.Quick.Combine
import GMP.Quick.Rank

/-! # Each current-rank query has a uniform constant cost -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}


def Rate (c : ℕ) :=
  ∀ R N y buf, (pick R N y buf).2 ≤ c

theorem rate : ∃ c, Rate c := pick_price

attribute [local irreducible] pick

theorem rank_correct {c : ℕ} (fee : Rate c) (base : rankAt D.1.1 = r 0)
    (valid : Chart L (r 0) (r t) p)
    (bound : ∀ x < L, r 0 x < L) (built : Built p 96 R L p.size buf) :
    ReadsRank L (c+11) (rank (D,(R,L+1),p,buf)) (r t) := by
  obtain ⟨f,h,eq⟩ := valid
  have spec (x : ℕ) (hx : x < L) :
      let z := rank (D,(R,L+1),p,buf) x
      z.1 = r t x ∧ z.2 ≤ c+11 := by
    have pos : (D.1.1[x]?.getD (0,0)).2 = r 0 x := by rw [← base]; rfl
    have hh := built.every _ (bound _ hx)
    simp only [rank,Cost.bind,Cost.read,Cost.add,Cost.sub,ret,pos,pick_eq]
    refine ⟨?_,by have := fee R (L+1) (r 0 x+1) buf; omega⟩
    rw [eq _ hx]
    exact found h (bound _ hx) hh
  exact ⟨fun x hx => (spec x hx).1,fun x hx => (spec x hx).2⟩

end GMP.Tour.Quick
