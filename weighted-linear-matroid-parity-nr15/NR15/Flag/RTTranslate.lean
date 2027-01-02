import NR15.Flag.RTBelow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' Y'' : Type} {u' : Route F n Y'} {u₀ : Route F n Y''}
  {k₀ m₀ m' t₀ : ℕ} {h h₁ δ g t : ℤ} {A S : Finset (Fin n)}

variable {Z : List (Fin n)} {f : Fin n → ℤ}

theorem Bounded.translated {U V : Finset ℕ} {p q : ℕ → Finset ℤ}
    (v : Bounded U p t) (d : ℤ)
    (c : ∀ z, (overlap V q z).card ≤ (overlap U p (z+d)).card) :
    Bounded V q t := by
  intro B
  let g := fun z : ℤ => z+d
  have h := v (B.image g)
  have a : Set.InjOn g ↑B := by intro i _ j _ e;exact add_right_cancel e
  rw [sum_image a,card_image_iff.mpr a] at h
  exact le_trans (sum_le_sum (fun z _ => Int.ofNat_le.mpr (c z))) h

theorem Below.lift (h : Below u u' color m m' f)
    (r : Quoted u m κ) (p : i ∈ A)
    (z : ∀ j ∈ Z, j ∈ A) (b : f i ≤ g)
    (w : Bounded (path (orderTag n κ) Z 0 m) (levels (orderTag n κ) i) t) :
    Bounded (targets u' m' i S A g) (interval u' m' i) t := by
  apply w.translated (u'.tall m' i)
  intro x
  let T := hits u' m' i S A g x
  have m₁ (k) (t : k ∈ T) : k < m' ∧ i ∈ u'.zone k ∧ f i ≤ crown u' m' i (k+1) := by
    obtain ⟨e,c,d,_⟩ := hits_mem.mp t
    exact ⟨e,live p c,b.trans d⟩
  have m₂ (k) (t : k ∈ T) := h.fetch (m₁ k t).1 (m₁ k t).2.1 (m₁ k t).2.2
  choose! a v y l d using m₂
  apply card_le_card_of_injOn a
  · intro k e
    obtain ⟨_,c,_,u₁,u₂⟩ := hits_mem.mp (show k ∈ T from e)
    have g₁ := v k e
    have g₂ := y k e
    change a k ∈ overlap (path (orderTag n κ) Z 0 m) (levels (orderTag n κ) i) (x + u'.tall m' i)
    simp only [overlap,path,mem_filter,mem_Ico]
    refine ⟨⟨⟨Nat.zero_le _,g₁⟩,?_⟩,?_⟩
    · intro j j₀
      have a₀ : j ∈ u.zone (a k) := g₂.zone.symm ▸ live (z j j₀) c
      rw [r.area _ g₁] at a₀
      exact a₀
    rw [levels,mem_Icc,r.price _ g₁,r.length _ g₁,r.height g₁.le,d k e,g₂.start]
    unfold front crown at u₁ u₂
    have := l k e
    omega
  intro k e l m j
  have a₀ := (y k e).start
  rw [j,(y l m).start] at a₀
  have f₀ := Age.first h.new (m₁ k e).1 (m₁ k e).2.1
  have f₁ := Age.first h.new (m₁ l m).1 (m₁ l m).2.1
  rw [a₀] at f₁
  exact f₀.unique f₁


end NR15.Flag.RT
