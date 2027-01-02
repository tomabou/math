import NR15.Flag.RTJoint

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

/-- The columns of the provisional forest which are below the moving
front retain their records. The amount of motion is constant on a slot. -/
structure Below (u : Route F n Y) (u' : Route F n Y') (color : Fin n → Bool)
    (m m' : ℕ) (f : Fin n → ℤ) : Prop where
  old : RunsTo u color m
  new : RunsTo u' color m'
  slot : ∀ k < m, ∀ i ∈ u.zone k, ∀ j ∈ u.zone k, f i = f j
  before : ∀ i, u'.tall m' i ≤ u.tall m i + f i
  still : ∀ i h, h + f i ≤ u'.tall m' i → ContainedBelow u m u' m' i h
  same : ∀ i, f i < u'.tall m' i → u.price 0 i = u'.price 0 i

variable {f : Fin n → ℤ}

theorem Below.wait (h : Below u u' color m m' f) (v : k < m') (a : i ∈ u'.zone k)
    (b : j ∈ u'.zone k) (d : f i ≤ crown u' m' i (k+1)) :
    waitTime u m i j = waitTime u' m' i j := by
  have x := (Age.first h.new v a).stop
  unfold crown at d
  exact wait_equal h.old h.new v a b (h.still _ _ (by omega))
    (by have := h.before i; omega)

theorem Below.same_fee (h : Below u u' color m m' f)
    (r : o < m) (v : k < m') (a : i ∈ u'.zone k)
    (b : j ∈ u'.zone k) (d : f i ≤ crown u' m' i (k+1))
    (w : WitnessAt u u' i o k) :
    u.price o j = u'.price k j := by
  have y : i ∈ u.zone o := w.zone.symm ▸ a
  have z : j ∈ u.zone o := w.zone.symm ▸ b
  have d' : f j ≤ crown u' m' j (k+1) := by
    rw [← h.slot o r i y j z, ← Vote.joint_crown h.new v
      (((h.new _ v).join _ _).mpr (.inr ⟨a,b⟩))]
    exact d
  have n₀ : u.tall o j = u'.tall k j := by
    have c₁ := h.wait v a b d
    have c₂ := h.wait v b a d'
    have x := w.start
    have e₀ := layer_crown h.old r y z
    have e₁ := layer_crown h.new v a b
    rw [waitTime,waitTime,mirrored u m j i,mirrored u' m' j i] at c₂
    unfold waitTime at c₁
    unfold crown at e₀ e₁
    omega
  have g := (Age.first h.new v b).stop
  unfold crown at d'
  have := duration_nonneg u' k j
  exact price_below h.old h.new r.le v.le n₀ (h.same _ (by omega)) (h.still _ _ (by omega))

theorem Below.fetch (h : Below u u' color m m' f)
    (v : k < m') (a : i ∈ u'.zone k) (d : f i ≤ crown u' m' i (k+1)) :
    ∃ o < m, WitnessAt u u' i o k ∧ u'.dur k ≤ u.dur o ∧
      u.price o (u.top o) = u'.price k (u'.top k) := by
  have g := Age.last h.new v a
  have u₁ : u'.tall (k+1) i + f i ≤ u'.tall m' i := by unfold crown at d; omega
  have l := h.before i
  obtain ⟨o,r,t⟩ := Age.exists (u:=u) (i:=i) (m:=m) g.nonneg (by omega)
  obtain ⟨j,v₁,x,y⟩ := h.still i _ u₁ o r _ g.stop t
  have t₁ := x.unique g
  subst j
  refine ⟨o,r,y,?_,?_⟩
  · have c := t.stop
    rw [u'.tall_next,u.tall_next,ite_eq_left a,ite_eq_left t.live,y.start] at c
    omega
  rw [y.top]
  exact h.same_fee r v a (h.new k v).held d y


end NR15.Flag.RT
