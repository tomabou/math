import FastLDMI.Arms.TJ.Cull.Change

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

variable [DecidableEq K] {p : Plane K}

def First : List Bool → ℕ → Prop
  | [],_ => False
  | x::_,0 => x = true
  | x::l,n+1 => x = false ∧ First l n

variable {a₀ b₀ : List Bool}

theorem first_left (h : n < a₀.length) : First (a₀ ++ b₀) n ↔ First a₀ n := by
  induction a₀ generalizing n with
  | nil => simp at h
  | cons i a ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [List.cons_append,First,and_congr_right_iff]
                exact fun _ => ih (Nat.lt_of_succ_lt_succ h)

theorem first_right (h : a₀.length ≤ n) :
    First (a₀ ++ b₀) n ↔ true ∉ a₀ ∧ First b₀ (n-a₀.length) := by
  induction a₀ generalizing n with
  | nil => simp
  | cons i a ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.cons_append,First,ih (Nat.le_of_succ_le_succ h),List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      cases i <;> simp [and_assoc]

theorem inactive_append :
    true ∉ a₀ ++ b₀ ↔ true ∉ a₀ ∧ true ∉ b₀ := by simp

theorem inactive_cons :
    true ∉ e::a₀ ↔ e = false ∧ true ∉ a₀ := by cases e <;> simp

theorem eligible {i : I} (h : Allowed U ρ) : Can (decide (i ∈ U)) (ρ i) := by
  by_cases t : i ∈ U
  · exact .inl (decide_eq_true t)
  exact .inr (h i t)

theorem unit_ok (U : Finset I) (K : Type) [Field K] :
    Allowed U (0 : I → K) := fun _ _ => rfl

theorem override {ρ : I → K} (h : Allowed U ρ)
    (a : Can (decide (i ∈ U)) x) : Allowed U (Function.update ρ i x) := by
  intro j t
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact a.resolve_left (mt of_decide_eq_true t)
  rw [Function.update_of_ne e,h _ t]

def fuse (Z : Finset I) (ρ η : I → K) (i : I) := if i ∈ Z then ρ i else η i

theorem fuse_ok (h : Allowed U ρ) (r : Allowed U η) (Z : Finset I) :
    Allowed U (fuse Z ρ η) := by
  intro i t; simp only [fuse,h i t,r i t,ite_self]

end Cull

end
end FastLDMI.Arms.TJ
