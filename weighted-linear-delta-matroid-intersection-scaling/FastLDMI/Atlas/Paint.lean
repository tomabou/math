import FastLDMI.Atlas.Apply

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}


def move (H : Matrix V V K) (x : Ink V K) : Ink V K := (Hᵀ*x.1*H,x.2*H)

@[simp] theorem move_id (x : Ink V K) : move 1 x = x := by simp [move]

theorem move_twice (A B : Matrix V V K) (x : Ink V K) :
    move B (move A x) = move (A*B) x := by simp [move,transpose_mul,Matrix.mul_assoc]

def paint (v : Axis V) (C : Finset V) (p : Engine V K) (x : Ink V K) := do
  let A ← fst x
  let X ← snd x
  let B ← post v C p A
  let Y ← pre v C p B
  let Z ← post v C p X
  Pulse.join Y Z

def paintFee (v : Axis V) (C : Finset V) (k : ℕ) := 13+3*partFee v C k

theorem paint_ok (s : Sends C H k p₀) (v : Axis V) (x : Ink V K) :
    (paint v C p₀ x).Ensures (fun y => y = move H x) (paintFee v C k) := by
  let t := partFee v C k
  unfold paint
  refine Ensures.mono (n:=2+1+(2+1+(t+1+(t+1+(t+1+4))))) ?_
    (by unfold paintFee;dsimp [t];omega)
  apply after_time (n:=2) le_rfl
  apply after_time (n:=2) le_rfl
  apply (post_ok s v x.1).then_do
  rintro _ rfl
  apply (pre_ok s v _).then_do
  rintro _ rfl
  apply (post_ok s v x.2).then_do
  rintro _ rfl
  refine ⟨?_,le_rfl⟩
  simp [move,Pulse.join,Matrix.mul_assoc]

theorem paint_bound (b : v.len ≤ M^2) (d : 0 < M) (k : ℕ) :
    paintFee v C k ≤ 4*k+640*M^2*(C.card+1) := by
  unfold paintFee partFee
  have h : 1 ≤ M^2 := one_le_pow₀ d
  linarith only [h,b,Nat.mul_le_mul_right C.card h,Nat.mul_le_mul_right C.card b,Nat.zero_le k]


end
end FastLDMI.Atlas
