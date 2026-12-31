import NR53.InitLabPeriodRestage
import NR53.InitLabPeriodMotionDepth
import NR53.InitLabPeriodCurrentLengths

/-! The reconstructed stack exposes the exact seed duration and the quoted prices of the compact tape. -/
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
open NR53.Branched.Rescan.Period.Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}

theorem Bound.seed_duration (i b t d : ℕ) (h : Pile F) :
    lengthAt (seedPath i b t d h) d = t := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [seedPath_succ,← level_pop]
    rw [← length_at_same (Pile.previous ..) (by rw [seedPath_height];omega)]
    exact ih _

theorem Bound.Reentry.hidden_time (w : Reentry F) (i : Fin w.width)
    (h : w.hidden i.val = true) :
    currentLengths w.width w.restored i.val = w.lengths i.val := by
  rw [currentLengths,tab_in _ _ i.isLt,Reentry.restored,deposited,renewPiles]
  simp only [tab_in _ _ i.isLt,anchor,ite_eq_left h,seedPath_height,Nat.add_sub_cancel]
  exact seed_duration ..

def Bound.Reentry.Quoted (w : Reentry F) :=
  leafPrice w.width (w.stock.strip w.restored) = leafFees w.width w.source.table

theorem Bound.InPort.quoted (w : InPort x τ₁ b root mask v X)
    (q : Face x root X (topForm Ω B) p P B)
    (g : Tops x (topForm Ω B) root (origins x n) p x.count X.full B P f G)
    (s : SurfaceData τ₁ x X p Ω)
    (a : Restart.Marks τ₁ u₀) (b₁ : UniformGate τ₁ x.rows)
    (len : Mem ℕ) (d D t : ℕ) :
    (incoming x v b u₀ m d D t mask len).Quoted := by
  have y := w.dormant q
  obtain ⟨f₁,G₁,z⟩ := (w.landing q s).full (y.tops q w.count w.current w.entries g)
  unfold Reentry.Quoted Reentry.restored Reentry.depot Reentry.stock Reentry.mapped Reentry.file
  rw [show (incoming x v b u₀ m d D t mask len).width = n from w.size]
  exact z.fees_read a b₁ rfl rfl

end NR53.Branched.Rescan.Period
