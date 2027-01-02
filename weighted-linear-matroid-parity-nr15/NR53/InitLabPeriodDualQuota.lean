import NR53.InitLabPeriodMotionSites
import NR53.InitLabPeriodMotionFee
import NR53.InitLabPeriodDualCharge

/-! The physical movement budget comes directly from the old and new live invariants, with no stamp or screen supplied as executable advice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

theorem Live.quota
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (v' : Live (a₁:=a₁) τ₁ (Branched.start (moved z₀ 1) 0) c b root Y₁
      opt rank H N d D (t+2) ρ₀ y₀ R' g₀ q₀ e₀)
    (span : D = opt.1^2) (s₀ : Slim.Start F) :
    Kit.Quota (Kit.package t z₀ c s₀ b Y₁) opt.1 N := by
  have h := v'.window.age
  have pos : 1 ≤ opt.1 := by
    by_contra! k
    have z : opt.1 = 0 := by omega
    rw [z] at span
    norm_num at span
    omega
  have space := v.window.room
  have width : n ≤ N := by omega
  obtain ⟨_,old⟩ := v.stage.image.branches
  obtain ⟨_,new⟩ := v'.stage.image.branches
  have cc := v'.stage.display.size
  refine ⟨pos,by omega,old.root.data.length.le.trans width,v.rows.trans v.window.cap,
    new.root.data.length.le.trans width,cc.le.trans width,?_⟩
  intro i hi lit
  let j : Fin n := ⟨i,hi.trans_eq cc⟩
  let y := Branched.start (moved z₀ 1) 0
  have lim : (y.2 i).2.1 - c.levels n j ≤ 4*D+(t+2) :=
    (depth_bound (v'.station.clock.depth j) (Nat.sub_le ..)).trans
      (v'.station.clock.time j).upper
  have eq : c.levels n j = 1 := cutoff v'.station lit
  have u : D ≤ opt.1^12 := span.le.trans
    (Nat.pow_le_pow_right pos (by decide : 2 ≤ 12))
  change (y.2 i).2.1 ≤ 8*opt.1^12
  omega

end Bound

end NR53.Branched.Rescan.Period
