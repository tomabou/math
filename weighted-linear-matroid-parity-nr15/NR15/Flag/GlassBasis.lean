import NR15.Flag.GlassKnown
import NR15.Root.MdTopLevel
import NR15.Tier.RvDock

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open Old in
theorem under (z : Upper.Taped (orderTag n κ).Known h₀ t c ρ π τ s Q A₀) :
    Old.basis n κ (t+c.nodes) = (mat A₀).comp (Old.basis n κ t) := by
  induction z with
  | real h => exact Old.under h
  | cut =>
    rw [Upper.nodes,Nat.add_zero]
    have a : mat (LinearEquiv.refl F (Ext F (Fin n → F))) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change (vac (1:Ext F (Fin n → F)))⁻¹ • firstVec (gen F x) = x
      rw [map_one,inv_one,one_smul,first_atom]
    rw [a]; rfl
  | merge t _ _ g f =>
    rw [Upper.nodes,← Nat.add_assoc,f,g,unit_mat t.built.operator t.built.confined.one]
    rfl
  | @raise o γ _ _ _ _ _ _ _ _ _ h _ t _ _ _ _ _ _ _ _ e f =>
    rw [Upper.nodes,← Nat.add_assoc,unit_mat t.built.operator t.built.confined.one,lift_mat]
    change (Old.advance n κ (o+γ.nodes)).comp (Old.basis n κ (o+γ.nodes)) = _
    rw [Old.advance,Old.delta,known_pin e,e.row,shear_eq,f]
    rfl
  | adjust _ _ _ t => exact t

theorem basis_eq (z : Upper.Taped (orderTag n κ).Known h₀ 0 c ρ π τ s Q A₀)
    (v : κ.1 = c.nodes) :
    mat A₀ = Matrix.toLin' (chain (Reel.step n κ) (fun _ => True) κ.1)ᵀ := by
  have e := under z
  rw [zero_add,← v,Reel.basis] at e
  simp only [Reel.full,Nat.zero_add] at e
  exact e.symm

theorem inverse (z : Upper.Taped (orderTag n κ).Known h₀ 0 c ρ π τ s Q A₀)
    (v : κ.1 = c.nodes) (g : Slice.Raw n w κ D p₀) :
    Uncut.change (Slice.fullTable κ K) (mat A₀) = K := by
  rw [basis_eq z v,transport_change]
  exact g.undo _ _

theorem faithful (z : Upper.Taped (orderTag n κ).Known h₀ 0 c ρ π τ s Q A₀)
    (v : κ.1 = c.nodes) (g : Slice.Raw n w κ D p₀) :
    Function.Injective (mat A₀) := by
  rw [basis_eq z v]
  exact Matrix.mulVec_injective_iff_isUnit.mpr (by rw [Matrix.isUnit_transpose];exact g.charge _)

theorem tone (g : Slice.Raw n w κ D p₀) (a : Alt K)
    (v : Graded K w Bool.not) :
    Graded (Slice.fullTable κ K) w Bool.not := by
  suffices h : ∀ k, k ≤ κ.1 → Graded (Slice.through κ (fun _ => True) K k) w Bool.not from
    h _ le_rfl
  intro k b
  induction k with
  | zero => rw [Slice.start_at]; exact v
  | succ k ih =>
    have u : k < κ.1 := b
    specialize ih u.le
    intro i j e
    rw [Slice.through_step g a u trivial,Slice.changed] at e
    by_cases l : Slice.through κ (fun _ => True) K k i j ≠ 0
    · exact ih _ _ l
    rw [not_ne_iff.mp l] at e
    by_cases l₁ : Old.delta n κ k i * Slice.through κ (fun _ => True) K k (Old.pin n κ k) j ≠ 0
    · obtain ⟨r,h⟩ := mul_ne_zero_iff.mp l₁
      rw [(g.proper u).color _ r]
      exact ih _ _ h
    rw [not_ne_iff.mp l₁,sub_zero,zero_sub,neg_ne_zero] at e
    obtain ⟨r,h⟩ := mul_ne_zero_iff.mp e
    rw [(g.proper u).color _ r]
    exact ih _ _ h

end NR15.Flag.Glass
