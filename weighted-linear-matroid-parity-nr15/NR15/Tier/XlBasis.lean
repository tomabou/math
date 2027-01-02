import NR15.Tier.XlBefore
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


structure Fit (u : Route F n Y) (v : Route F n Y') (m m' k l : ℕ)
    (L : Set (Fin n)) : Prop where
  older : k ≤ m
  newer : l ≤ m'
  closed : Sealed u k L
  height : ∀ j ∈ L, u.tall k j = v.tall l j
  hold : ∀ j ∈ L, ContainedBelow u m v m' j (u.tall k j)

theorem Fit.previous (q : RunsTo u color m) (r : RunsTo u' color m')
    (g : Fit u u' m m' k l' L) (w : i ∈ L)
    (a : Age u i o (u.tall k i - 1)) :
    ∃ b < l', Age u' i b (u'.tall l' i - 1) ∧ u.top o = u'.top b ∧
      u.zone o = u'.zone b ∧ u.col o = u'.col b ∧
      Fit u u' m m' o b (u.zone o) := by
  obtain ⟨b,n,t,d⟩ := a.within (g.height i w) (g.hold i w) g.older g.newer
  have h := (last_height g.older a).1
  have e := h.trans_le g.older
  have z : u.zone o ⊆ L :=
    fun _ f => (g.closed.layer (fun _ v => q _ (v.trans_le g.older)) h a.live f).mp w
  have rep (j) (y : j ∈ u.zone o) : WitnessAt u u' j o b := by
    have y' : j ∈ u'.zone b := d.zone ▸ y
    obtain ⟨b',_,t',v⟩ := (a.final q g.older y).within
      (g.height _ (z y)) (g.hold _ (z y)) g.older g.newer
    rwa [← t'.unique (t.final r g.newer y')]
  refine ⟨b,n,t,d.top,d.zone,?_,e.le,(n.trans_le g.newer).le,
    (q _ e).closed,fun j y => (rep _ y).start,?_⟩
  · funext j
    by_cases y : j ∈ u.zone o
    · exact (rep _ y).col
    have y' : j ∉ u'.zone b := d.zone ▸ y
    have g₁ : u.col o j = 0 := Classical.byContradiction (fun v => y (((q _ e).support _ v).1))
    have g₂ : u'.col b j = 0 :=
      Classical.byContradiction (fun v => y' (((r _ (n.trans_le g.newer)).support _ v).1))
    rw [g₁,g₂]
  intro j y p m₁ t₀ h₁
  exact g.hold _ (z y) _ m₁ _ (h₁.trans_le (tall_increasing u j h.le))

theorem Fit.equals (q : RunsTo u color m) (r : RunsTo u' color m')
    (h : u.basis 0 = LinearMap.id) (h' : u'.basis 0 = LinearMap.id)
    (g : Fit u u' m m' k l' L) : ∀ i ∈ L, u.basis k z₁ i = u'.basis l' z₁ i := by
  induction k using Nat.strong_induction_on generalizing l' L with
  | h k ih =>
    intro i w
    rcases eq_or_lt_of_le (duration_nonneg u k i) with t|t
    · have d : u.tall 0 i = u.tall k i := by rw [← t];simp [Route.tall]
      have f : u'.tall 0 i = u'.tall l' i := by
        rw [← g.height i w,← t]
        simp [Route.tall]
      rw [← flat_basis q (Nat.zero_le _) g.older d,
        ← flat_basis r (Nat.zero_le _) g.newer f,h,h']
    obtain ⟨o,e,a⟩ := Age.exists (by omega : 0 ≤ u.tall k i - 1) (by omega : u.tall k i - 1 < u.tall k i)
    obtain ⟨b,n,t',p,s,v,f⟩ := g.previous q r w a
    have h₁ := last_height g.older a
    have h₂ := last_height g.newer t'
    have j := ih o e f
    have r₀ := q o (e.trans_le g.older)
    rw [← flat_basis q h₁.1 g.older h₁.2,← flat_basis r h₂.1 g.newer h₂.2,
      basis_next r₀,basis_next (r _ (n.trans_le g.newer)),j i a.live,p,← v]
    have d : u.col o ⬝ᵥ u.basis o z₁ = u.col o ⬝ᵥ u'.basis b z₁ := by
      apply sum_congr rfl
      intro i _
      by_cases x : u.col o i = 0
      · rw [x,zero_mul,zero_mul]
      rw [j _ (r₀.support _ x).1]
    rw [d]

end NR15.Radius
