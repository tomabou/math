import FastLDMI.Tier.Batch.Mix

/-! # Component-local equality of sealed tables -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}

variable {Z R : Bin V K} {C D : V → Prop}

section
omit [Field K] [DecidableEq V]

theorem SameBank.refl (C : V → Prop) (Y : Bin V K) : SameBank C Y Y :=
  fun _ _ => ⟨rfl,rfl,rfl⟩

theorem SameBank.symm (a : SameBank C Y Z) : SameBank C Z Y :=
  fun i p => ⟨(a i p).1.symm,(a i p).2.1.symm,(a i p).2.2.symm⟩

theorem SameBank.trans (a : SameBank C Y Z) (b : SameBank C Z R) : SameBank C Y R :=
  fun i p => ⟨(b i p).1.trans (a i p).1,(b i p).2.1.trans (a i p).2.1,
    (b i p).2.2.trans (a i p).2.2⟩

theorem SameBank.sub (a : SameBank C Y Z) (b : ∀ i, D i → C i) : SameBank D Y Z :=
  fun i p => a i (b i p)

theorem SameBank.owner (a : SameBank C Y Z) (p : C i) : Z.owner i = Y.owner i :=
  (a i p).1

theorem SameBank.read (a : SameBank C Y Z) (p : C i) : Z.read i = Y.read i :=
  (a i p).2.1

theorem SameBank.under (a : SameBank C Y Z) (p : C i) : Z.under i = Y.under i :=
  (a i p).2.2

theorem SameBank.free (a : SameBank C Y Z) :
    (∀ i, C i → Z.owner i = none) ↔ (∀ i, C i → Y.owner i = none) := by
  constructor
  · intro z i p
    rw [← a.owner p]
    exact z i p
  intro y i p
  rw [a.owner p]
  exact y i p

theorem SameBank.pinned (a : SameBank C Y Z) :
    (∀ i, C i → Z.owner i = some h) ↔ (∀ i, C i → Y.owner i = some h) := by
  constructor
  · intro z i p
    rw [← a.owner p]
    exact z i p
  intro y i p
  rw [a.owner p]
  exact y i p

end

omit [Field K] in
theorem mix_active (d : Axis V) (x : Deck V K) (Y : Bin V K) (t : h ∈ x.roots) :
    SameBank (x.part h) Y (mix d x Y).val := by
  simpa only [if_pos t] using mix_match d x Y h

omit [Field K] in
theorem mix_passive (d : Axis V) (x : Deck V K) (Y : Bin V K) (t : h ∉ x.roots) :
    SameBank (x.part h) (x.bins h) (mix d x Y).val := by
  simpa only [if_neg t] using mix_match d x Y h

end
end FastLDMI.Tier.Batch
