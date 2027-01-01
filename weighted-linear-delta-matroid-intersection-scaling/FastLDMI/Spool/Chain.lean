import FastLDMI.Spool.Step

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spool
open Shear Pulse Parcel
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable {H : Matrix V W K} {o : V} {q' : V → ℤ} {c : W → K}
variable [DecidableEq K]
variable {S : State V W K} {Z : List (Move V K)} {e : Move V K}

/-- Moves are listed with the most recent step at the head. -/
inductive Chain (C : Finset V) : List (Move V K) → (V → ℤ) → (ℤ → ℕ) → Prop
  | nil (q) : Chain C [] q (fun _ => 0)
  | cons {e Z q q' f x y} (prev : Chain C Z q f) (same : ∀ i, i ≠ e.1 → q' i = q i)
      (side : ∀ i, i ∉ C → e.2 i = 0) (ok : InRange q' e.2 x y) :
      Chain C (e::Z) q' (fun p => bill x y p + f p)

def clean (C : Finset V) (L : List (Term V W K)) :=
  ∀ u ∈ L, ∀ j ∉ C, u.2 j = 0

theorem clean_erase (a : clean C L) (o : V) : clean C (L.map (cut o)) := by
  intro u t j p
  obtain ⟨b,d,rfl⟩ := List.mem_map.mp t
  by_cases r : j = o
  · simp [cut,r]
  simp [cut,Function.update_of_ne r,a b d j p]

theorem clean_effect (a : clean C L) (j : V) (p : j ∉ C) (i : W) :
    effects L i j = 0 := by
  rw [Batched.effects_at]
  exact sum_eq_zero fun k _ => by rw [a _ (List.get_mem ..) j p,mul_zero]

def stack (v : Axis V) (w : Axis W) (A : Matrix V W K) (Z : List (Move V K)) :=
  roll Z ref (A,[]) (step v w)

def product : List (Move V K) → Matrix V V K
  | [] => 1
  | e::Z => product Z * Shear.add e.1 e.2

theorem stack_eq (v : Axis V) (w : Axis W) (A : Matrix V W K) (e : Move V K)
    (Z : List (Move V K)) :
    (stack v w A (e::Z)).val = (step v w e (stack v w A Z).val).val := rfl

theorem stack_val (v : Axis V) (w : Axis W) (A : Matrix V W K) (Z : List (Move V K)) :
    actual (stack v w A Z).val = Aᵀ * product Z := by
  induction Z with
  | nil => simp [actual,stack,roll,product]
  | cons e Z ih => rw [stack_eq,step_val,ih,product,Matrix.mul_assoc]

theorem stack_count (v : Axis V) (w : Axis W) (A : Matrix V W K) (Z : List (Move V K)) :
    (stack v w A Z).val.2.length = Z.length := by
  induction Z with
  | nil => rfl
  | cons e Z ih => rw [stack_eq,step_length,ih,List.length_cons]

theorem stack_ok (u : Chain C Z q f) (v : Axis V) (w : Axis W) (A : Matrix V W K) :
    Spread q (stack v w A Z).val.2 f ∧ clean C (stack v w A Z).val.2 := by
  induction u with
  | nil => exact ⟨.nil,by simp [clean,stack,roll]⟩
  | cons _ t w r ih =>
    rw [stack_eq,step_pair]
    refine ⟨.cons r (cleared ih.1 t),?_⟩
    exact fun b k => (List.mem_cons.mp k).elim (fun h => h.symm ▸ w) (clean_erase ih.2 _ b)

theorem stack_le (u : Chain C Z q f) (h₀ : ∀ i, f i ≤ h) (v : Axis V) (w : Axis W)
    (A : Matrix V W K) :
    (stack v w A Z).time ≤ 3+Z.length*(87+7*v.len+7*w.len+91*Z.length+20*w.len*h) := by
  induction u with
  | nil => simp [stack,roll]
  | @cons e Z q q' f x y prev _ _ _ ih =>
    have l : ∀ i, f i ≤ h := fun i => (Nat.le_add_left ..).trans (h₀ i)
    have p := stack_ok prev v w A
    have t := step_le p.1 v w e
    rw [stack_count] at t
    have g := ih l
    have c := Nat.mul_le_mul_left (20*w.len) (l (q e.1))
    change 4+1+1+(stack v w A Z).time+1+(step v w e (stack v w A Z).val).time ≤ _
    rw [List.length_cons,Nat.succ_mul]
    linarith only [g,t,c,Nat.zero_le Z.length]


end
end FastLDMI.Spool
