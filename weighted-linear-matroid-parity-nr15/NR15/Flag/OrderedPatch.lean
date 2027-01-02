import NR15.Flag.OrderedIndexed
import NR15.Flag.OrderedPrimary

/-! Modify every active principal simultaneously. The array is
interpreted by its leading terms, independently of how these are
realized on the external table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


namespace Braid
variable (c : Braid w tip ord pos)
  (rise : ∀ i j, ord i < ord j → pos i < pos j)
  {f : Fin w.length → ℤ}

def used (p : Fin w.length) := ∃ i < c.n, pos (c.item i) = p

def patch (p : Fin w.length) :=
  if u : c.used p then c.adjusted (Classical.choose u) else emitted w p

include rise in
theorem select (a : i < c.n) : c.patch (pos (c.item i)) = c.adjusted i := by
  have u : c.used (pos (c.item i)) := ⟨i,a,rfl⟩
  rw [patch,dite_eq_left u]
  apply congrArg c.adjusted
  obtain ⟨p,h⟩ := Classical.choose_spec u
  rcases lt_trichotomy (Classical.choose u) i with d|d|d
  · exact ((rise _ _ (c.ordered _ _ d a)).ne h).elim
  · exact d
  exact ((rise _ _ (c.ordered _ _ d p)).ne h.symm).elim

theorem adapt : Adapt w c.patch := by
  intro p
  rw [patch]
  split
  next u =>
    obtain ⟨v,h⟩ := Classical.choose_spec u
    have e := (c.covers v).row
    rw [h] at e
    exact e
  exact ⟨1,one_ne_zero,by simp⟩

theorem pure
    (u : solid s (s (tip (c.item i))) (c.pointer i)) :
    solid s (s (tip (c.item i))) (c.adjusted i) := by
  intro j n
  by_cases g : j = tip (c.item i)
  · exact congrArg s g
  apply u j
  intro t
  apply n
  simp [adjusted,Skew.axis,Pi.single_eq_of_ne g,t]

theorem preserves (h : ∀ i, solid s (f i) (emitted w i))
    (a : ∀ i, Primary w (tip i) (pos i))
    (d : ∀ i < c.n, solid s (s (tip (c.item i))) (c.pointer i)) :
    ∀ p, solid s (f p) (c.patch p) := by
  intro p
  rw [patch]
  split
  next u =>
    obtain ⟨v,t⟩ := Classical.choose_spec u
    have e := h _ _ (a (c.item (Classical.choose u))).seen
    rw [t] at e
    rw [← e]
    exact c.pure (d _ v)
  exact h _

end Braid
end NR15.Flag.Ordered.TF
