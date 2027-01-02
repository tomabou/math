import NR15.Shoal.Active
import NR15.Peak.Frame
import NR15.Tier.WdCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

variable {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem near (a : BoardReady τ A w L J l s α q A₀) (i : Fin n) :
    s.run.start n i ≤ s.run.old n i + 8 := by
  change (s.input.fill s.pairs).2.2 i.val ≤ s.input.fees i.val + 8
  rw [a.count]
  by_cases t : i ∈ Set.range (Branched.layout τ).leg
  · obtain ⟨⟨i,b⟩,rfl⟩ := t
    rw [Raise.on_leg a.holds.names]
    have e := Raise.change_bit s.input i
    split at e <;> omega
  rw [Raise.off_legs a.holds.names t le_rfl];omega

theorem pressure (a : BoardReady τ A w L J l s α q A₀)
    (m : X.hit = hits (Branched.layout τ) s.input.old s.input.next) (i : Fin n) :
    pulseAt s u.owner i ≤ Peak.credit X u i := by
  have h : spikes s u.owner i ⊆ Reach.marks X (cell u i) := by
    intro j v
    obtain ⟨e,d⟩ := (mem_filter.mp v).2
    have z : s.run.old n j ≠ s.run.start n j :=
      (Review.Data.changed_mem.mp d).2
    exact mem_filter.mpr ⟨Set.mem_toFinset.mpr (by rw [m];exact inside a z),e.symm⟩
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card h)) (by norm_num : (0:ℤ) ≤ 8)

theorem inside_pair (g : BasisMove (Branched.layout τ) G) :
    Internal (Recording.label τ) G := by
  intro i j h
  rcases g.group _ _ h with rfl|⟨k,b,c,rfl,rfl⟩
  · rfl
  change τ.snd (τ.name (τ.place (.inl k,b))) = τ.snd (τ.name (τ.place (.inl k,c)))
  simp [Reprice.Task.name]


end NR15.Shoal
