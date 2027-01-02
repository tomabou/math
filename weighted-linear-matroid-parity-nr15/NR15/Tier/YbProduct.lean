import NR15.Tier.YbMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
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


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

variable {v₂ w₂ : Route F n (Fin n)} {ℓ l₂ m₂ : ℕ}

variable {stops : Set ℕ} {δ : ℤ}

variable {r₀ : Route F n (Fin n)}
local notation "S₀" => Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ

open NR15.Filtered
variable {A B : ℕ → Prop} {a₁ b₁ : ℕ} {R : ℕ → ℕ → Prop}


structure CoupledSteps (u : Route F n Y) (w : Route F n Y') (m l : ℕ)
    (A B : ℕ → Prop) (G : Matrix (Fin n) (Fin n) F) (R : ℕ → ℕ → Prop) : Prop where
  pairs : Braid u.zone w.zone m l (Function.Embedding.refl (Fin n)) R
  old : ∀ k < m, A k ↔ ∃ o, R k o
  new : ∀ j < l, B j ↔ ∃ o, R o j
  single : Single R
  inject : ∀ ⦃i j k⦄, R i k → R j k → i = j
  same : ∀ ⦃k o⦄, R k o → u.top k = w.top o ∧ ∀ i, u.col k i = w.col o i
  fixed : ∀ ⦃k o⦄, R k o → ∀ i ∈ u.zone k, ∀ j,
    G i j = (1 : Matrix (Fin n) (Fin n) F) i j
  localAt : ∀ ⦃k o⦄, R k o → ∀ i j, G i j ≠ 0 → j ∈ u.zone k → i ∈ u.zone k

namespace CoupledSteps
variable (p₁ : CoupledSteps u u' m m' A B G R)
include p₁

theorem old_disjoint (e : k < m) (x : A k) (w : o < k) (r : ¬ A o)
    (i) (g : i ∈ u.zone k) (h : i ∈ u.zone o) : False := by
  obtain ⟨ℓ,d⟩ := (p₁.old _ e).mp x
  have v : i ∈ u'.zone ℓ := (p₁.pairs.mem (g:=i) d).mp g
  obtain ⟨t,_,b⟩ := p₁.pairs.lower d _ v _ w h
  exact r ((p₁.old o (w.trans e)).mpr ⟨_,b⟩)

theorem new_disjoint (e : k < m') (x : B k) (w : o < k) (r : ¬ B o)
    (i) (g : i ∈ u'.zone k) (h : i ∈ u'.zone o) : False := by
  obtain ⟨ℓ,d⟩ := (p₁.new _ e).mp x
  obtain ⟨t,_,b⟩ := p₁.pairs.other d _ g _ w h
  exact r ((p₁.new o (w.trans e)).mpr ⟨_,b⟩)

theorem old_split (q : RunsTo u color m) :
    chain (shearAt u) (fun _ => True) m =
      chain (shearAt u) A m * chain (shearAt u) (fun k => ¬A k) m :=
  Filtered.split _ _ (fun _ e a _ b c =>
    shear_commute (q _ e) (q _ (b.trans e)) (p₁.old_disjoint e a b c))

theorem new_split (q : RunsTo u' color m') :
    chain (shearAt u') (fun _ => True) m' =
      chain (shearAt u') B m' * chain (shearAt u') (fun k => ¬B k) m' :=
  Filtered.split _ _ (fun _ e a _ b c =>
    shear_commute (q _ e) (q _ (b.trans e)) (p₁.new_disjoint e a b c))

theorem common (q : RunsTo u' color m') :
    chain (shearAt u) A m = chain (shearAt u') B m' := by
  apply Filtered.reorder (R:=R)
  · intro k e x
    obtain ⟨l,w⟩ := (p₁.old _ e).mp x
    have v := (p₁.pairs.valid w).2
    exact ⟨l,v,(p₁.new _ v).mpr ⟨k,w⟩,w⟩
  · intro l e x
    obtain ⟨k,w⟩ := (p₁.new _ e).mp x
    have v := (p₁.pairs.valid w).1
    exact ⟨k,v,(p₁.old _ v).mpr ⟨l,w⟩,w⟩
  · intro k o w
    obtain ⟨x,y⟩ := p₁.same w
    rw [shearAt,shearAt,x,funext y]
  · exact fun _ _ _ d e => p₁.single d e
  · exact fun _ _ _ d e => p₁.inject d e
  intro k l i j d e h g
  apply shear_commute (q _ (p₁.pairs.valid d).2) (q _ (p₁.pairs.valid e).2)
  intro s x y
  exact (lt_asymm g) (p₁.pairs.along e d h s y x)

theorem fixed_chain (q : RunsTo u color m) : Commute G (chain (shearAt u) A m) := by
  apply Filtered.commute
  intro k h g
  obtain ⟨_,e⟩ := (p₁.old _ h).mp g
  exact quiet_commute (q _ h) (p₁.fixed e) (p₁.localAt e)

end CoupledSteps
end NR15.Radius
