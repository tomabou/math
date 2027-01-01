import FastLDMI.Blocking.Pipe.Tree.Expansion

/-! Potential paying for actual children, including the terminal pair tickets. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

def stake (n : ℕ) := n * (Nat.log 2 n+1)

def reserve (l : List (Group N K)) := (l.map (fun X => stake X.size)).sum

@[simp] theorem reserve_nil : reserve ([] : List (Group N K)) = 0 := rfl

@[simp] theorem reserve_cons : reserve (X::ll) = stake X.size + reserve ll := by
  simp [reserve]

@[simp] theorem reserve_append : reserve (ll++rr) = reserve ll + reserve rr := by
  simp [reserve]

theorem mass_bound (X : Group N K) (e : X ∈ ll) : X.size ≤ mass ll := by
  induction ll with
  | nil => cases e
  | cons Z l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp e with rfl|v
    · exact Nat.le_add_right _ _
    exact (ih v).trans (Nat.le_add_left _ _)

theorem mass_length (ll : List (Group N K)) : ll.length ≤ mass ll := by
  induction ll with
  | nil => exact le_rfl
  | cons X l ih => rw [mass_cons,List.length_cons];unfold Group.size;omega

theorem mass_cost (ll : List (Group N K)) : mass ll ≤ reserve ll :=
  List.sum_le_sum fun X _ => Nat.le_mul_of_pos_right X.size (Nat.succ_pos _)

theorem reserve_le (r : ℕ) (e : ∀ X ∈ ll, Nat.log 2 X.size + 1 ≤ r) :
    reserve ll ≤ mass ll * r := by
  induction ll with
  | nil => simp
  | cons X l ih =>
    rw [mass_cons,reserve_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (e X (.head _)))
      (ih fun _ v => e _ (.tail _ v))

theorem reserve_of (e : mass ll ≤ n) : reserve ll ≤ stake n :=
  (reserve_le _ fun X v => Nat.add_le_add_right
    (Nat.log_mono_right ((mass_bound X v).trans e)) 1).trans (Nat.mul_le_mul_right _ e)

theorem split_funds (e : mass ll ≤ n) (b : ∀ X ∈ ll, 2*X.size ≤ n) :
    mass ll + reserve ll ≤ stake n := by
  have t : reserve ll ≤ mass ll * Nat.log 2 n := by
    apply reserve_le
    intro X m
    rw [← Nat.log_mul_base (by decide : 1 < 2) (by unfold Group.size;omega : X.size ≠ 0),
      Nat.mul_comm]
    exact Nat.log_mono_right (b _ m)
  exact (Nat.add_le_add e (t.trans (Nat.mul_le_mul_right _ e))).trans_eq
    (by unfold stake;ring)

end
end FastLDMI.Blocking.Tree
