import FastLDMI.Window.Queue.Action

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable [Fintype V]

def apply (c : Bool) (l : List (Slot V K)) (X : Matrix V V K) :=
  l.foldr (fun a B => a.effect c B) X

def forward (l : List (Slot V K)) := (l.map Slot.forward).prod

omit [Fintype V] [DecidableEq V] in
theorem apply_append (c : Bool) (l m : List (Slot V K)) (X : Matrix V V K) :
    apply c (l++m) X = apply c l (apply c m X) := by simp [apply]

theorem forward_append (l m : List (Slot V K)) :
    forward (l++m) = forward l * forward m := by simp [forward]

theorem forward_cons (a : Slot V K) (l : List (Slot V K)) :
    forward (a::l) = a.forward * forward l := by simp [forward]

omit [Fintype V] [DecidableEq V] in
theorem apply_cons (c : Bool) (a : Slot V K) (l : List (Slot V K)) (X : Matrix V V K) :
    apply c (a::l) X = a.effect c (apply c l X) := rfl

omit [Fintype V] [DecidableEq V] in
theorem alt (l : List (Slot V K)) (h : Alt X) : Alt (apply true l X) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact a.alt ih

def Legal (l : List (Slot V K)) := ∀ a ∈ l, a.legal

theorem unit (u : Legal l) : IsUnit (forward l).det := by
  induction l with
  | nil => simp [forward]
  | cons a l ih =>
    rw [forward_cons,det_mul]
    exact (Slot.unit (u a List.mem_cons_self)).mul (ih (fun p m => u _ (List.mem_cons_of_mem _ m)))

theorem action (u : Legal l) (X : Matrix V V K) :
    apply false l X = X * (forward l)⁻¹ := by
  induction l with
  | nil => simp [forward,apply]
  | cons a l ih =>
    rw [apply_cons,Slot.right_effect,ih (fun p m => u _ (List.mem_cons_of_mem _ m)),
      forward_cons,Matrix.mul_inv_rev,Slot.inverse (u _ List.mem_cons_self),Matrix.mul_assoc]

theorem congruence (u : Legal l) (h : Alt X) :
    apply true l X = (forward l)⁻¹ᵀ * X * (forward l)⁻¹ := by
  induction l with
  | nil => simp [forward,apply]
  | cons a l ih =>
    rw [apply_cons,Slot.both _ (alt _ h),ih (fun p m => u _ (List.mem_cons_of_mem _ m)),
      forward_cons,Matrix.mul_inv_rev,Slot.inverse (u _ List.mem_cons_self),Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

end Queue

end
end FastLDMI.Gliding
