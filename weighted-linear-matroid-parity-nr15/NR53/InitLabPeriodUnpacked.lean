import NR53.InitLabPeriodReentry
import NR53.StackRunFunding
import NR53.BookRunRates

/-! The scan directory and the prefix restoration share the same posting budget. Only the prefix length depends on elapsed period time. -/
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
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
variable {Q : ι → ℕ} {X₀ : Type}

namespace Bound
namespace Reentry
variable (z₀ : Reentry F)

def steps := 4*z₀.span+z₀.elapsed
def price := max (Slim.bookCost z₀.saved.1) ((z₀.width:ℝ)*((z₀.steps+1:ℕ):ℝ))
def delay := logFactor z₀.ranges.1.1

theorem booked : Slim.bookCost z₀.saved.1 ≤ z₀.price := le_max_left _ _
theorem lookup : (z₀.width:ℝ)*((z₀.steps+1:ℕ):ℝ) ≤ z₀.price := le_max_right _ _

theorem lower : Fast.timing (z₀.file,z₀.ranges) ≤ z₀.price := by
  have d₀ := (Slim.step_size z₀.saved.1).2.2
  have t : (z₀.saved.1.1.1.1.count:ℝ) ≤
      ((z₀.saved.1.1.1.1.count:ℝ)+1)*Slim.stepTime z₀.saved.1 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) d₀)
  apply le_trans _ ((Slim.book_room z₀.saved.1).trans z₀.booked)
  rw [Fast.timing,add_comm]
  exact add_le_add le_rfl t

theorem positive : 1 ≤ z₀.price := (Fast.time_pos _).trans z₀.lower

theorem axes : (z₀.width:ℝ) ≤ z₀.price :=
  (le_add_of_nonneg_right zero_le_one).trans
    ((Fast.time_room (z₀.file,z₀.ranges)).2.1.trans z₀.lower)

structure Unpacked : Prop where
  saved : Slim.Fits z₀.saved
  short : ∀ j < z₀.width, z₀.hidden j = true → (z₀.file.towers j).2.1 ≤ z₀.steps

variable {z₀} (u₀ : Unpacked z₀)
include u₀

theorem Unpacked.good : Fast.Good z₀.file z₀.ranges :=
  ⟨u₀.saved.good.partition,u₀.saved.good.inside,u₀.saved.good.live,u₀.saved.good.hit⟩

theorem Unpacked.pairs : (z₀.tags:ℝ) ≤ z₀.price :=
  (Nat.cast_le.mpr u₀.saved.count).trans z₀.axes

end Reentry

theorem InPort.unpacked (w : InPort x τ b root mask v X) (q : Face x root X E p P B)
    (g : Tops x E root (origins x n) p x.count X.full B P f G)
    (u₀ : Mem F) (d : ℕ) (s : Distance n D t x mask len) :
    (incoming x v b u₀ m d D t mask len).Unpacked := by
  refine ⟨w.saved q u₀ d D t len,?_⟩
  intro j h a
  have m₀ : j < x.width := h
  let k := (⟨j,m₀.trans_eq w.size⟩ : Fin n)
  have b₀ := s.upper k a
  have e := (w.dormant q).towers q w.count w.current w.entries w.size
  change ((refreshed x.width x b.2.1).towers j).2.1 ≤ 4*D+t
  rw [w.size,e,File.towers,tab_in _ _ m₀,File.line,tab_in _ _ m₀]
  exact (depth_bound (g.past (X.hidden_subset ((w.marks k).mp a))).1 le_rfl).trans b₀

end Bound

end NR53.Branched.Rescan.Period
