import FastLDMI.Tier.Track.Leaf

/-! # Reassembling equality of restrictions to the children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}

theorem weave_same (a : Tier.Local g N) (b : Tier.Local g A) (D : Finset V)
    (d : ∀ i, Plane (block (Subtype.val : Polar.Part g i → V) A *
      graph (cut g i D) 0))
    (u : ∀ i, Same (block (Subtype.val : Polar.Part g i → V) N * graph (cut g i D) 0)
      (block (Subtype.val : Polar.Part g i → V) A * graph (cut g i D) 0)) :
    Same (N * graph D 0) (A * graph D 0) := by
  have p := weave_coord g (fun i => block (Subtype.val : Polar.Part g i → V) N) D
  have q := weave_coord g (fun i => block (Subtype.val : Polar.Part g i → V) A) D
  rw [a.weave] at p
  rw [b.weave] at q
  exact p.symm.trans ((Bundle.same d (fun i => (u i).symm)).symm.trans q)

theorem child_store (y : DTree.Warp (F α) ρ o b)
    {p : V → ℤ} (t : Rewrite.Origin e (z.stage α.val) (z.stage (α.val+1))
      (F α) E N G A f p)
    {c : Heads (DTree.down (F α) ρ)}
    (d : ∀ i₀, ρ (c i₀).val = i₀.val) (i₀ : Names ((F α).item.low.m ∘ ρ)) :
    let u := DTree.below ρ (DTree.down (F α) ρ) i₀ (c i₀)
    Stored G (z.stage α.val).bank ((z.stage α.val).part u) u
      (z.stage α.val).q A ((z.stage α.val).nodes u) := by
  dsimp only [DTree.below]
  have h := t.children _ ((y.outer (z.step α)).mem (c i₀).val)
  have m := (z.step α).inside (y.span.mem (c i₀).val)
  have k := m.1.trans (show (F α).item.low.m (ρ (c i₀).val) = i₀.val from
    congrArg Subtype.val (c i₀).property)
  rw [k] at h
  rw [d]
  exact h

theorem child_cut (G : W → I) (D : Finset V) (i : I) :
    cut G i (pull ρ D) = pull (DTree.below ρ G i) D := by
  ext
  simp [DTree.below]


end
end FastLDMI.Tier.Track
