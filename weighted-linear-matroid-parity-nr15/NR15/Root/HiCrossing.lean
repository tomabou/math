import NR15.Root.HiBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

set_option maxHeartbeats 920000 in
theorem crossing (j₀ : Bridge τ (currentPin n z₀) (evalAt n z₀.1.1.1.2) C x pack.1.tape α Q D)
    (a : FrameOn d₁ z₀ C)
    (tag : FixedTags (currentPin n z₀) τ pack)
    (u₀ : Supports A w L J S l ν' pack β q P₀ A₀ H)
    (v : ∀ i : Fin n, pack.2.2 i.val = 0 → pack.1.table.2 i.val = x.2 i.val)
    (b : readable n pack.1.table = cut pack.2.2 (readable n x)) :
    Respects d₁ (Branched.start (convert pack).1 0) := by
  obtain ⟨φ,Y,s₁⟩ := u₀.full
  have r := s₁.view_uncut u₀.marks u₀.uniform pack.2.1
  have w' : cut pack.2.2 (transport D C) = physical (wholeForm pack.1 H A₀) := by
    apply unveil u₀
    rw [b,j₀.raw]
  have k := s₁.reading (v:=pack.2.1) u₀.marks u₀.uniform
  have pin : Follows (currentPin n z₀) (currentPin n (Branched.start (convert pack).1 0)) := by
    rw [show currentPin n (Branched.start (convert pack).1 0) = φ from k.1]
    exact j₀.agrees tag u₀ s₁
  refine ⟨fun i j t => a.same _ _ (pin _ _ t),?_⟩
  intro i j h
  change _ ≤ evalAt n pack.1.fees i + evalAt n pack.1.fees j
  rw [s₁.price]
  by_cases e : currentPin n z₀ i = currentPin n z₀ j
  · rw [a.same _ _ e]
    erw [k.2] at h
    exact (u₀.legal _ _ h).1
  have e₁ := mt (pin i j) e
  have v₀ := r.exterior e₁
  rw [← w'] at v₀
  obtain ⟨i₀,j₁,q₁⟩ := from_cut (v₀.symm ▸ h : cut pack.2.2 (transport D C) i j ≠ 0)
  rw [j₀.fee tag u₀ s₁ v i₀,j₀.fee tag u₀ s₁ v j₁]
  exact a.move j₀.internal j₀.carries e q₁

end Logbook
end NR15.Root.High
