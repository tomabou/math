import FastLDMI.Window.Crown.Last
import FastLDMI.Window.Summary

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}
variable [Field K] {q : V → ℤ} {f : V → K} {r : Option V}

/-- Information required before an exposed parent can reach length zero. -/
structure Ranked (l : List V) (C : Finset V) (m : V → V) (h : V)
    (q : V → ℤ) (f : V → K) : Prop where
  tail : ∃ H, Major C m H ∧ ∀ i ∈ H, ∀ j ∈ C \ H, Later l i j
  last : ∀ j ∈ C, f j ≠ 0 → q j = q h → Later l h j

def Whole (C D : Finset V) := ∀ i ∈ C, ∀ j ∈ C, i ∈ D ↔ j ∈ D

theorem Ranked.keep (x : Ranked l C m h q f) (s : Whole C D) (p : h ∈ C) :
    Ranked (OrderTape.sortBy D l) C m h q f := by
  obtain ⟨H,r,u⟩ := x.tail
  refine ⟨⟨H,r,fun i a j b => (u i a j b).keep (s _ (r.subset a) _ (mem_sdiff.mp b).1)⟩,
    fun j a b c => (x.last j a b c).keep (s _ p _ a)⟩

omit [Field K] in
theorem Major.whole (x : Major C m H) (p : D ⊆ C) (q : ∀ i ∈ D, ∀ j ∈ D, m i = m j) :
    Whole D (C \ H) := by
  intro i a j b
  simp only [mem_sdiff,p a,p b,true_and,not_iff_not]
  exact x.stay (p a) (p b) (q _ a _ b)

theorem Ranked.suffix (x : Ranked l C m h q f) (s : ∀ j ∈ C, j ∈ l) :
    ∃ H, Major C m H ∧ Gliding.suffix l.idxOf C H := by
  obtain ⟨H,r,u⟩ := x.tail
  refine ⟨H,r,r.subset,?_⟩
  intro i p j e t
  by_contra w
  have v := (u i p j (mem_sdiff.mpr ⟨e,w⟩)).order (s j e)
  have y := le_antisymm t v
  have a := List.idxOf_lt_length_iff.mpr (s _ (r.subset p))
  have b := List.idxOf_lt_length_iff.mpr (s _ e)
  have eq : i = j := (List.idxOf_get a).symm.trans
    ((congrArg l.get (Fin.ext y)).trans (List.idxOf_get b))
  exact w (eq ▸ p)

theorem Ranked.endpoints (x : Ranked l C m h q f)
    (s : ∀ j ∈ C, j ∈ l) (c : h ∈ C) :
    ∃ H, Major C m H ∧ Gliding.suffix l.idxOf C H ∧
      ∀ i ∈ H, f i ≠ 0 → q i = q h → h ∈ H ∧ l.idxOf i ≤ l.idxOf h := by
  obtain ⟨H,r,u⟩ := x.suffix s
  refine ⟨H,r,u,?_⟩
  intro i a p t
  have b := (x.last _ (r.subset a) p t).order (s _ (r.subset a))
  exact ⟨u.2 _ a _ c b,b⟩

end Crown

end
end FastLDMI.Gliding
