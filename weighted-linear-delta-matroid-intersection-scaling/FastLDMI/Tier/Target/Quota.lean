import FastLDMI.Tier.Target.Index

/-! # The old keys fit two seat arrays and each whole owner fits one -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}

variable {Φ : V → Finset V}


theorem Exact.cap (z : Exact ξ α Φ) (w : Tiny.seats ξ.mate) (h : V) :
    (Φ h).card ≤ (singles ξ.mate).card := by
  refine (card_le_card (t:=reals ξ.mate) ?_).trans w
  exact fun j r => in_reals.mpr ((z h j).mp r).axis

theorem Exact.all (z : Exact ξ α Φ) (f : Frame ξ α η) :
    (∑ h, (Φ h).card) ≤ Fintype.card V := by
  let U : V → Finset V := fun h => (Φ h).image (η.row h)
  have size (h : V) : (U h).card = (Φ h).card := by
    apply card_image_of_injOn
    intro i a j b e
    exact (f.disjoint ((z h i).mp a) ((z h j).mp b) e).2
  have separate : ((univ : Finset V) : Set V).PairwiseDisjoint U := by
    intro i _ j _ d
    apply Finset.disjoint_left.mpr
    intro k a b
    obtain ⟨u,t,e⟩ := Finset.mem_image.mp a
    obtain ⟨r,y,m⟩ := Finset.mem_image.mp b
    exact d (f.disjoint ((z i u).mp t) ((z j r).mp y) (e.trans m.symm)).1
  have e := card_le_univ (univ.biUnion U)
  rwa [card_biUnion separate,sum_congr rfl (fun i _ => size i)] at e

theorem Exact.twice (z : Exact ξ α Φ) (f : Frame ξ α η) (w : Tiny.seats ξ.mate) :
    (∑ h, (Φ h).card) ≤ 2*(singles ξ.mate).card := by
  have a := Finset.card_filter_add_card_filter_not (s:=univ) (fun i => ξ.mate i = i)
  rw [card_univ] at a
  have b : (reals ξ.mate).card ≤ (singles ξ.mate).card := w
  change (singles ξ.mate).card + (reals ξ.mate).card = _ at a
  have := z.all f
  omega
end
end FastLDMI.Tier.Target
