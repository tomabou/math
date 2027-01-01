import FastLDMI.Shade.Ordered

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

def hits (D : Finset V) (r : List (Event V K)) (E : Finset V) :=
  r.countP (fun y => decide (quiet D y.scope ∧ E ⊆ y.scope))

def guard (D : Finset V) (r : List (Event V K)) (R : ℕ) (E : Finset V) :=
  decide (R < hits D r E)

structure Closed (D : Finset V) (φ : Finset V → Bool) : Prop where
  reduce : ∀ {E F}, E ⊆ F → φ F = true → φ E = true
  empty : ∀ {E}, φ E = true → quiet D E

theorem closed (D : Finset V) (r : List (Event V K)) (R : ℕ) :
    Closed D (guard D r R) := by
  constructor
  · intro E F k p
    apply decide_eq_true
    apply lt_of_lt_of_le (of_decide_eq_true p)
    clear p
    unfold hits
    induction r with
    | nil => exact le_rfl
    | cons o r ih =>
      simp only [List.countP_cons,decide_eq_true_eq]
      apply Nat.add_le_add ih
      split
      · rename_i a
        rw [if_pos (show quiet D o.scope ∧ E ⊆ o.scope from ⟨a.1,k.trans a.2⟩)]
      exact Nat.zero_le _
  intro E a
  by_contra y
  have w : hits D r E = 0 :=
    List.countP_eq_zero.mpr fun _ _ e =>
      y (Disjoint.mono_right (of_decide_eq_true e).2 (of_decide_eq_true e).1)
  simp [guard,w] at a

theorem count_above (a : Extracted P J X L r Y M) (D : Finset V) (k : i ∈ C) :
    hits D r C = above (spine D i Y) C := by
  unfold hits above
  induction a with
  | nil _ g => rw [visit_nil g]; simp
  | @snoc r W B Y M o w g ih =>
    rw [List.countP_append,ih]
    by_cases s : i ∈ o.scope
    · rw [visit_in g _ s,put]
      by_cases t : quiet D o.scope
      · simp [t,List.countP_cons]
      simp [t]
    have t : ¬C ⊆ o.scope := fun d => s (d k)
    simp [t,visit_out g _ s]

theorem calibrate (a : Extracted P J X L r Y M) (D : Finset V) (i : V) (R : ℕ) :
    Calibrated i R (spine D i Y) (guard D r R) := by
  intro E k
  rw [guard,decide_eq_true_eq,count_above a D k]


end
end FastLDMI.Shade
