import NR15.WP.Measure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Measure

variable {arg : Args F X} {y₀ : Answer F}

theorem quick_select (v : Sensor F X) :
    Quick F (fun x : Test F X => extra (select v x) * (Cursor.fee v (cur x)+1))
      (select v) := by
  have t := Quick.choice (show Fixed F (both (F:=F) (X:=X)) by circuit)
    (quick_large v) (Quick.fixed (fun _ => 0) (show Fixed F (small (X:=X)) by circuit))
  refine t.enlarge ?_
  intro x
  unfold select
  split
  · apply Nat.mul_le_mul_left (full x + 1)
    exact Nat.succ_le_succ (Nat.le_add_left ..)
  exact Nat.zero_le _

theorem quick_run (v : Sensor F X) : Quick F (cost v) (run v) := by
  have y := (Cursor.quick_main v).compose
    (show Fixed F (fun x : Args F X => x.1.1) by circuit)
  have q := (Quick.fixed (F:=F) (cost v) Fixed.var).pair
    (y.enlarge (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  exact q.after (quick_select v) (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_left ..))

def work (v : Sensor F X) (x : Args F X) := Cursor.count v x.1.1 + extra (run v x)
def overlap (v : Sensor F X) (x : Args F X) := both (turn v x)

theorem extra_eq (v : Sensor F X) (x : Args F X) :
    extra (run v x) = if overlap v x then x.1.1.1.1.1+1 else 0 := by
  unfold overlap run select
  split <;> rfl

theorem left_eq (v : Sensor F X) (x : Args F X) :
    left (run v x) = if overlap v x then x.1.1.1.1.1 else Cursor.find v x.1.1 := by
  unfold overlap run select
  split <;> rfl

theorem work_bound (v : Sensor F X) (x : Args F X) :
    work v x ≤ x.1.1.1.2+x.1.1.1.1.1+2 := by
  rw [work,extra_eq,Cursor.count]
  split <;> omega

theorem work_amort (v : Sensor F X) (x : Args F X) :
    work v x + left (run v x) ≤ x.1.1.1.2 + 1 + 2 * extra (run v x) := by
  rw [work,left_eq,extra_eq,Cursor.count]
  have := Cursor.lt v x.1.1
  split <;> omega

theorem reverse_zero (v : Sensor F X) (x : Args F X) :
    reverse (run v x) = true → coeff (run v x) = 0 := by
  unfold run select
  split
  · exact fun h => Bool.false_ne_true h |>.elim
  exact fun _ => rfl

theorem cut_eq (v : Sensor F X) (x : Args F X) :
    cut (run v x) = max x.2.1 (Cursor.main v x.1.1).2 := by
  unfold run select
  split <;> rfl

theorem left_bound (v : Sensor F X) (x : Args F X) (w : x.1.1.1.2 ≤ x.1.1.1.1.1) :
    left (run v x) ≤ x.1.1.1.1.1 := by
  rw [left_eq]
  split
  · exact le_rfl
  exact (Cursor.lt ..).trans w

end Measure
end NR15.WP
