import FastLDMI.DTree.Prepare

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # Inductive service on arbitrary enumerated components -/

abbrev Inquiry (V K : Type) :=
  ∀ {W : Type} [Fintype W] [DecidableEq W],
    Index W → (W → V) → W → Child W K

def Responds (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k)
    (U : ℝ) (M : ℕ) (run : Inquiry V K) :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (v : Index W) (ρ : W → V) (h : W) (r : W → K),
    Slice (z.stage t) ρ h → r ≠ 0 →
    let b := run v ρ h r
    Claim z σ d ρ h (r h ≠ 0) b.value ∧ r ⬝ᵥ b.value.ray ≠ 0 ∧
      (b.cost:ℝ) ≤ U * (reserve M J t ρ b.value:ℝ)

variable {G : W → I} {M N : ℕ} {U : ℝ} {d : t ≤ k} {exec : Inquiry V K}
    {φ : V → ℕ} {reg : Registry G} {hold : Prop}

def subcalls (exec : Inquiry V K) (ρ : W → V) (reg : Registry G) : Children G K :=
  fun i => exec (reg.rows i) (below ρ G i) (reg.head i)

def Assigned (z : Route.Locus policy J) (t : ℕ) (ρ : W → V) (reg : Registry G) :=
  ∀ i, Slice (z.stage t) (below ρ G i) (reg.head i)

omit [Fintype I] in
theorem calls_paid (a : Assigned z t ρ reg) (g : Responds z σ d U M exec)
    (hold : Prop) (i : I) (r : Part G i → K) (n : r ≠ 0) (q : hold → r (reg.head i) ≠ 0) :
    let b := subcalls exec ρ reg i r
    requires z σ d ρ reg.head hold i b.value ∧ r ⬝ᵥ b.value.ray ≠ 0 ∧
      (b.cost:ℝ) ≤ price U M J t ρ G i b.value := by
  obtain ⟨p,j,k⟩ := g (reg.rows i) _ _ _ (a i) n
  exact ⟨⟨p.raised,p.stamp,fun h => p.fixed (q h),p.informs⟩,j,k⟩

theorem defaults (a : Assigned z t ρ reg) (b : Registry.Active J t ρ reg)
    (u : 1 ≤ U) (hold : Prop) (d : t ≤ k) :
    Online.Default reg.head reg.busy (requires z σ d ρ reg.head hold) (price U M J t ρ G) := by
  intro i e
  have y := not_ne_iff.mp (mt (b i).mpr e)
  exact ⟨Claim.zero (a i) σ _ y hold,price_nonneg u _ _ _ _ _ _ _⟩

theorem hollows (a : Assigned z t ρ reg) (b : Registry.Active J t ρ reg)
    (hold : Prop) (d : t ≤ k) :
    Online.Empty reg.head reg.busy (requires z σ d ρ reg.head hold) := by
  intro i e k p
  have y := not_ne_iff.mp (mt (b i).mpr e)
  exact p.raised.empty (vacant (a i) σ d y).faced

omit [DecidableEq W] in
theorem registry_ok {α : Fin k} (w : Warp (J α) ρ o h)
    (v : Index W) (q : Flags J φ) (z : Route.Locus policy J) :
    let x := (Registry.build v ((J α).item.low.m ∘ ρ) ρ φ α.val).value
    (∀ i, ρ (x.head i).val = i.val) ∧
      Assigned z α ρ x ∧ Registry.Active J α ρ x := by
  have u := z.step α
  obtain ⟨_,_,_,_,_,_,a,_⟩ := w.old u
  obtain ⟨b,c⟩ := a.low.heads (w.outer u)
  have f := Registry.head_at v ρ φ α.val (G:=(J α).item.low.m ∘ ρ)
    (fun i => ⟨b i,c i⟩)
  exact ⟨f,w.child u f,Registry.active v _ ρ q α.isLt.le⟩

end
end FastLDMI.DTree
