import FastLDMI.Atlas.Slice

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
open Rack Redo
variable {g : Guide V} {I : Finset V}


def atLeast (n : ℕ) := do
  let t ← Pulse.le 1 n
  test t (fun _ => ref n) (fun _ => ref 1)

theorem atLeast_val (n : ℕ) : (atLeast n).val = max 1 n := by
  simp only [atLeast,bind_val,Pulse.le,test_val,ref_val,decide_eq_true_eq]
  split <;> omega

theorem atLeast_time (n : ℕ) : (atLeast n).time = 7 := by
  simp only [atLeast,bind_time,Pulse.le,test_time,ref_time,ite_self]

variable (F₀ : Current.Layout T K v v E M a (M^2) β R)
include F₀
theorem narrow (d : Lists g I) :
    Current.Layout T K v (slots g.len) E M a (max 1 g.len) β R := by
  have l : g.len ≤ M^2 := by rw [d.length]; exact (card_le_univ I).trans (v.length_eq.symm.le.trans F₀.base)
  exact ⟨⟨⟨F₀.shape.side,F₀.shape.front,F₀.shape.back,le_max_left ..,max_le F₀.square l⟩,
    F₀.base,F₀.cols,by rw [slots_len];omega,F₀.fuel,F₀.bits⟩,F₀.size,F₀.large,F₀.log⟩

theorem limited (g : Guide V) (z : ℕ) :
    64*(v.len+1)+1+(7+1+(6+v.len*(8+g.len*15)+1+
      (Current.stepFee β R (Current.fund M a (max 1 g.len)+z)+1+
      100*(v.len+1)*(g.len+1)))) ≤
      4*Current.stepFee β R (M^2*(g.len+1)+z) := by
  have d : Current.fund M a (max 1 g.len) ≤ 2*(M^2*(g.len+1)) := by
    unfold Current.fund
    rw [mul_left_comm 2]
    apply Nat.mul_le_mul_left; omega
  have h : 64*(v.len+1)+1+(7+1+(6+v.len*(8+g.len*15)+1+
      (1+100*(v.len+1)*(g.len+1)))) ≤ 500*M^2*(g.len+1) := by
    linarith only [F₀.square,F₀.base,Nat.mul_le_mul_right g.len F₀.base,
      Nat.mul_le_mul_right g.len F₀.square,Nat.zero_le g.len]
  have e := Nat.mul_le_mul_right (M^2*(g.len+1)) F₀.multiplier
  have u := Nat.mul_le_mul_left (Current.price β R) d
  unfold Current.stepFee
  linarith only [h,u,e,Nat.zero_le (M^2*(g.len+1)),Nat.zero_le (Current.price β R*z)]


end
end FastLDMI.Atlas
