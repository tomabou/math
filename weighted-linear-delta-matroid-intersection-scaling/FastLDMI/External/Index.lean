import FastLDMI.External.Tape
import FastLDMI.Pulse.Search

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def scale (x : ℕ) : ℕ → Pulse ℕ
  | 0 => ref 0
  | n+1 => do
    let _ ← minus (n+1) 1
    let y ← scale x n
    plus y x

theorem scale_val (x n : ℕ) : (scale x n).val = x*n := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [scale];simp [plus,ih,Nat.mul_succ]

theorem scale_le (x n : ℕ) : (scale x n).time = 1+10*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scale];simp only [bind_time,minus,plus,ih];omega

def sq (x : ℕ) := invoke (MM.Bank.repeated x 2)

theorem sq_val (x : ℕ) : (sq x).val = x^2 := by rw [sq,MM.Bank.repeated_eq];rfl

theorem sq_le (x : ℕ) : (sq x).time = 16 := rfl

def root (a : ℕ) := do
  let t ← greatest (k:=a) fun i => do
    let z ← sq i.val
    le z a
  ref t.val

theorem root_val (a : ℕ) : (root a).val = Nat.sqrt a := by
  rw [root,bind_val,ref_val]
  exact congrArg Fin.val (greatest_val (d:=⟨a.sqrt,Nat.lt_succ_of_le (Nat.sqrt_le_self a)⟩)
    (fun i => by simp only [bind_val,sq_val,Pulse.le,decide_eq_true_eq,Fin.le_def,Nat.le_sqrt']))

theorem root_le (a : ℕ) : (root a).time ≤ 18 + a*(20+40) := by
  rw [root,bind_time,ref_time]
  have p := greatest_le (k:=a) (p:=fun i => do
    let z ← sq i.val
    le z a) (n:=20) (fun i => le_rfl) (r:=a) Nat.lt_two_pow_self
  omega

def quotient (a k : ℕ) := do
  let t ← greatest (k:=a) fun i => do
    let z ← scale k i.val
    le z a
  plus t.val 1

theorem quotient_val (a : ℕ) (s : 0 < k) : (quotient a k).val = a/k+1 := by
  unfold quotient
  rw [bind_val]
  have m (i : Fin (a+1)) : ((do
      let z ← scale k i.val
      le z a) : Pulse Bool).val ↔ i ≤ (⟨a/k,Nat.lt_succ_of_le (Nat.div_le_self a k)⟩ : Fin (a+1)) := by
    simp only [bind_val,scale_val,Pulse.le,decide_eq_true_eq,Fin.le_def,Nat.le_div_iff_mul_le s,
      mul_comm k]
  rw [greatest_val m];rfl

theorem quotient_le (a k : ℕ) : (quotient a k).time ≤ 20+a*(10*a+45) := by
  rw [quotient,bind_time]
  have p := greatest_le (k:=a) (p:=fun i => do
    let z ← scale k i.val
    le z a) (n:=10*a+5) (fun i => by
      simp only [bind_time,scale_le,Pulse.le];omega) (r:=a) Nat.lt_two_pow_self
  rw [show 10*a+5+40 = 10*a+45 by omega] at p
  simp only [Pulse.plus]
  omega


end
end FastLDMI.External
