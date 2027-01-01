import FastLDMI.Global.Spoke.Union

/-! # The sum of the supporting-set bills is taken only on used children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {D₀ : Finset U} {b₀ : V → Finset V} {r₀ : V → Writer V} {n₀ : U → ℕ}

variable (b₁ : Surface P (Isle.inside C) x L) (sc₁ : Span (Isle.inside C) e)
    (z₁ : Badge.Frame X x e s) (ok : s.Allowed D₀)

include sc₁ z₁ ok in
theorem distinct : Set.InjOn (x.m ∘ e) ↑D₀ := by
  intro i p j q y
  apply (Port.distinct_iff.mp ok.2).1 p q
  exact sc₁.inj ((z₁.hub i).trans (y.trans (z₁.hub j).symm))

def total (γ : ℕ) (C : Finset V) (m : V → V) :=
  ∑ i ∈ sons C m, amount γ (part C m i)

include b₁ sc₁ z₁ ok in
theorem selected (a : Axis U) (w' : ∀ i ∈ sons C x.m, Marks (part C x.m i) i b₀
    (amount γ (part C x.m i)) (r₀ i)) (y : V → Bool) :
    (enlistAll a e x.m r₀ D₀ y).Ensures (Union y (fun j => ∃ i ∈ D₀, j ∈ b₀ (e i)))
      (3+a.len*25+total γ C x.m) := by
  have g : ∀ i ∈ D₀, ∀ y, (r₀ (x.m (e i)) (e i) y).Ensures
      (Union y (· ∈ b₀ (e i))) (amount γ (part C x.m (x.m (e i)))) := by
    intro i t
    refine w' _ (source b₁ (sc₁.mem i)) _ (mem_part.mpr ⟨sc₁.mem i,rfl⟩) ?_
    intro r
    have u : s.hub i = i := sc₁.inj ((z₁.hub _).trans r.symm)
    exact (Port.distinct_iff.mp ok.2).2 _ t (u.symm ▸ t)
  apply (group_cost g a y).mono
  apply Nat.add_le_add_left
  have j := distinct sc₁ z₁ ok
  have p : D₀.image (x.m ∘ e) ⊆ sons C x.m := by
    intro i h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact source b₁ (sc₁.mem _)
  have v := sum_le_sum_of_subset (f:=fun i => amount γ (part C x.m i)) p
  rw [sum_image j] at v
  exact v

end
end FastLDMI.Global.Spoke
