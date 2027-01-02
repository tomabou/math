import NR15.Exception.Chronology
import NR15.Exception.Indices
import NR15.Exception.Support
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


theorem next {p : Mem ℕ} {A X : Grid F} :
    Kernel.state p A X (t+1) x y =
      Kernel.state p A X t x y + A t x * Kernel.state p A X t (p t) y := rfl

theorem after :
    global κ X (t+1) x y = global κ X t x y + entry κ t x * global κ X t (src t) y := rfl

variable (p : Profile n d N H b Q κ m w Z g) (u₀ : Mode n d a l)
include p u₀

theorem embedded (h : ∀ x < a, w x = v → Y x y = X x y)
    (t₀ : t ≤ κ.1) (e : x < count (ars)) (y₁ : y < l) :
    Kernel.state (pivots κ (ars) (ts)) (coeff κ (ars) (ts)) (block (ars) l Y)
      (upto (ts) t) x y = global κ X t (row (ars) x) y := by
  induction t generalizing x with
  | zero =>
    change block (ars) l Y x y = X (row (ars) x) y
    rw [block,rectangle_in _ e y₁,h _ (axis_valid e).1 (axis_valid e).2]
  | succ t ih =>
    have a₁ : t < κ.1 := t₀
    rw [after]
    by_cases z : mask (ts) t
    · obtain ⟨r,f⟩ := sequence z a₁
      obtain ⟨k,s⟩ := pin_ok f
      rw [taken z,next,ih a₁.le e,ih a₁.le k,s,coeff,rectangle_in _ f e,r]
    have f : entry κ t (row (ars) x) = 0 := by
      by_contra w₀
      obtain ⟨c,f⟩ := Config.support p u₀ (axis_valid e).1 a₁ w₀
      exact z ((time_hit a₁).mpr ⟨c.trans (axis_valid e).2,f⟩)
    rw [keep z,ih a₁.le e,f,zero_mul,add_zero]

theorem section_in (h : ∀ x < a, w x = v → Y x y = X x y)
    (e : x < a) (c : w x = v) (y₁ : y < l) :
    sectionAt n b a l κ m w v Y x y = global κ X κ.1 x y := by
  obtain ⟨r,u⟩ := axis_right e c
  unfold sectionAt rewriteRows scatter
  rw [NR15.Scatter.value _ _ _ _ (axes_ok _ _ _) e,ite_eq_left ((axis_hit e).mpr c)]
  rw [Kernel.adaptive_value (fun _ j => (pin_ok j).1) r y₁]
  exact (embedded p u₀ h le_rfl r y₁).trans (by rw [u])

omit p u₀ in
theorem section_out (e : x < a) (c : w x ≠ v) :
    sectionAt n b a l κ m w v Y x = Y x := by
  unfold sectionAt rewriteRows scatter
  rw [NR15.Scatter.value _ _ _ _ (axes_ok _ _ _) e,ite_eq_right (mt (axis_hit e).mp c)]


end NR15.Exception.Crew
