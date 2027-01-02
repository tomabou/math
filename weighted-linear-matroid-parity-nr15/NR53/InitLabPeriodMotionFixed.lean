import NR53.InitLabPeriodRenewAdvance
import NR53.InitLabPeriodTileTime

/-! Prices below a retained virtual plate stay fixed throughout the numerical walk. Resetting isolated gates leaves every other original price unchanged. -/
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

theorem locked_price {μ : Fin n → ℕ}
    (v : Locked D t μ ρ₀ y) (p : 0 < D)
    (w : Front.Walk R y pieces y₀) (u : t + leftTime y < D+2)
    (h : 0 < μ i) :
    leafPrice n y₀ i = leafPrice n y i := by
  induction w generalizing t with
  | stop => rfl
  | @step U V f B R y y₀ l w _ ih =>
    have g := w.le
    have q : (piles n y i).1 ≠ 0 :=
      mt (v.depth i).head.mp (h.trans_le (v.time i).held).ne'
    have a := (v.next p w (by omega)).1
    rw [ih a (by rw [Look.spent];omega),StepView.quote w,Recording.shift,
      ite_eq_right (fun e => q e.1),add_zero]

theorem closed_price (a : Portals R y pieces g₀ q₀)
    (h : ¬g₀ i) (d₁ : Mem ℕ) :
    leafPrice n (Branched.start (close y d₁) 0) i = leafPrice n y i := by
  have q : zeroTips y i.val = y.1.1.1.2 i.val := by
    rw [zeroTips,a.stack.root.data.length,tab_in _ _ i.isLt,a.stack.root.data.input,
      a.gates.offGate _ h,ite_eq_left rfl]
  exact congrArg (fun l => originalPrice i (currentPin n y i) l (piles n y i)) q

end Bound

end NR53.Branched.Rescan.Period
