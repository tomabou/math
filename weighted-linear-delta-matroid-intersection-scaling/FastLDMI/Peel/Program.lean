import FastLDMI.Peel.Factor
import FastLDMI.Peel.Sift
import FastLDMI.Peel.Budget

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable [DecidableEq K]

abbrev Transform (V W K : Type) := Matrix V W K → Pulse (Matrix V W K)

def joinActions (b : Bool) (p q : Transform V W K) (A : Matrix V W K) :=
  test b (fun _ => q A >>= p) (fun _ => p A >>= q)

def Paid (p : Transform V W K) (X : Matrix V V K) (x : ℕ) :=
  ∀ A, (p A).Ensures (fun B => Bᵀ = Aᵀ * X) x

theorem Paid.compose {p q : Transform V W K} {X Y : Matrix V V K}
    (x : Paid p X n) (y : Paid q Y m) (A : Matrix V W K) :
    (p A >>= q).Ensures (fun B => Bᵀ = Aᵀ * (X*Y)) (n+1+m) := by
  apply (x A).then_do
  intro B t
  exact (y B).post fun B' d => by rw [d,t,Matrix.mul_assoc]

theorem paid_join (L : Unroll.Path P U s) (t : Latest J u) {p q : Transform V W K}
    (x : Paid p (action b (tape s (part s J u))) n)
    (y : Paid q (action b (tape s (J \ part s J u))) m) :
    Paid (joinActions b p q) (action b (tape s J)) (3+n+m) := by
  intro A
  cases b
  · obtain ⟨v,k⟩ := x.compose y A
    rw [forward L t]
    simp only [joinActions,Ensures,test_val,test_time,Bool.false_eq_true,if_false]
    exact ⟨v,by omega⟩
  obtain ⟨v,k⟩ := y.compose x A
  rw [backward L t]
  simp only [joinActions,Ensures,test_val,test_time,if_true]
  exact ⟨v,by omega⟩

def phase (T : MM.Seed) (v : Axis V) (w : Axis W) (M n : ℕ) (b : Bool)
    (loop : List (Item V K) → Transform V W K) (xs : List (Item V K)) (j : Item V K)
    (A : Matrix V W K) := do
  let z ← sift j xs
  let r ← fst z
  let y ← snd z
  let a ← fst j
  let o ← snd j
  joinActions b (perform T v w M n a b o r) (loop y) A

def sweep (T : MM.Seed) (v : Axis V) (w : Axis W) (M n : ℕ) (b : Bool) :
    ℕ → List (Item V K) → Transform V W K
  | 0, _, A => ref A
  | t+1, xs, A =>
    inspect xs (fun _ => ref A) fun j _ =>
      phase T v w M n b (sweep T v w M n b t) xs j A

theorem sweep_cons (T : MM.Seed) (v : Axis V) (w : Axis W) (M n : ℕ) (b : Bool)
    (t : ℕ) (xs : List (Item V K)) (j : Item V K) (A : Matrix V W K) :
    (sweep T v w M n b (t+1) (j::xs) A).val =
      (phase T v w M n b (sweep T v w M n b t) (j::xs) j A).val ∧
    (sweep T v w M n b (t+1) (j::xs) A).time =
      4+(phase T v w M n b (sweep T v w M n b t) (j::xs) j A).time :=
  ⟨rfl,rfl⟩

end
end FastLDMI.Peel
