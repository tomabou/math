import NR15.Descent.Step

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}


def cursor (x : Source F n) (m : Mem Bool) (y : Panel F) (d : ℕ)
    (A : Mem Chain.Strip) := dispatch (ask x m y) d A

structure Travel (x : Source F n) (m : Mem Bool) (y : Panel F)
    (d : ℕ) (A : Mem Chain.Strip) (a : Bank.Old F n)
    (y₀ : Panel F) (B : Mem Chain.Strip) (a₀ : Bank.Old F n) (k t b : ℕ) : Prop where
  plan : Route x B d a a₀ k t
  result : Valid x m y₀ a₀
  off : again (cursor x m y₀ (d+k) B) = false
  saved : ∀ r < d, B r = A r
  cost : debit x a + b ≤ debit x a₀ + k*Meter.unit n x.cap
  run : Walk Descent.action (cursor x m y d A) (cursor x m y₀ (d+k) B) b k

namespace Valid
variable (q : Valid x m y a)
include q

theorem stop (d : ℕ) (A : Mem Chain.Strip)
    (e : choose (ask x m y) = 0) (h : finished x a) :
    Travel x m y d A a y A a 0 0 0 := by
  refine ⟨.nil q.state h,q,?_,fun _ _ => rfl,by simp,?_⟩
  · change decide (0 < choose (ask x m y)) = false
    simp [e]
  rw [Nat.cast_zero]
  exact .nil _

theorem next (e : choose (ask x m y) = i.val+1) {s : Chain.Strip} {c u : ℕ}
    (h : Segment x a a₁ i u s) (z : Valid x m y₁ a₁) (w : debit x a + c ≤ debit x a₁)
    (r : send (ask x m y,i.val+1) (y₁,s) ((c+Meter.unit n x.cap:ℕ):ℝ))
    (v : Travel x m y₁ (d+1) (store A d s) a₁ y₀ B a₀ k t b) :
    Travel x m y d A a y₀ B a₀ (k+1) (u+t) (c+Meter.unit n x.cap+b) := by
  have j : B d = s := (v.saved d (Nat.lt_succ_self d)).trans (ite_eq_left rfl)
  have g : Descent.action (cursor x m y d A) (cursor x m y₁ (d+1) (store A d s))
      ((c+Meter.unit n x.cap:ℕ):ℝ) := by
    unfold cursor dispatch
    rw [e]
    refine ⟨decide_eq_true (Nat.succ_pos _), (y₁,s),r,?_,rfl⟩
    change (size (ask x m y₁):ℝ)+1 ≤ _
    rw [z.width]
    exact_mod_cast (show n+1 ≤ c+Meter.unit n x.cap by unfold Meter.unit;omega)
  refine ⟨.cons (i:=i) (j.symm ▸ h) v.plan,v.result,?_,?_,?_,?_⟩
  · rw [show d+(k+1) = d+1+k by omega];exact v.off
  · exact fun r l => (v.saved r (by omega)).trans (ite_eq_right l.ne)
  · rw [Nat.succ_mul]
    have := v.cost
    omega
  rw [show d+(k+1) = d+1+k by omega,Nat.cast_add]
  exact .cons g v.run
end Valid


end NR15.Descent
