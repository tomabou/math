import FastLDMI.Global.Feed.Vector

/-! # Feeding a ready block into future requests -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}
variable (cfg : Config T K v (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card ≤ a) (limit : mass l ≤ a)

def pass (T : MM.Seed) (v : Axis V) (M d : ℕ) (H : List Tag)
    (Y : Finset V) (l : Pack V K) (D : List (V → K)) := do
  let X ← array v D
  let n ← ref D.length
  let s ← Pulse.lt 0 n
  let m ← Pulse.test s (fun _ => ref n) (fun _ => ref 1)
  let B ← applyBlock T v (Redo.slots D.length) M m d H l Y X
  decode v B

def width (n : ℕ) := max n 1

def takePrice (β γ R : ℕ) (S : Finset ℕ) (M a e n d : ℕ) (l : Pack V K) :=
  (4+e*7+1+(2+(6+M^2*(8+e*11))))+1+
  (2+(3+1+(3+1+(price β γ R S M a (width e) n d l+16+1+
    (3+e*((4+M^2*11)+5+6))))))

include cfg in
theorem resize (h : e ≤ M^2) :
    Config T K v (Redo.slots e) M (width e) β γ R S := by
  refine ⟨cfg.base,cfg.small,?_,?_,?_,cfg.fuel,cfg.budget,cfg.bits,cfg.active,cfg.labels⟩
  · rw [Redo.slots_len]; unfold width; omega
  · unfold width; omega
  exact max_le h (Nat.one_le_pow _ _ cfg.base)

include cfg menu ok domain limit bound in
theorem pass_ok (h : l.length ≤ 2^d) (few : D.length ≤ M^2) :
    (pass T v M d H Y l D).Ensures (· = D.map (advance l))
      (takePrice β γ R S M a D.length Y.card d l) := by
  have c := applyBlock_ok (resize cfg few) ok menu h limit bound domain (frame D)
  have t : (array v D).time ≤ 4+D.length*7+1+(2+(6+M^2*(8+D.length*11))) := by
    refine (array_le ..).trans ?_
    have := cfg.small
    gcongr
  let w := result l (frame D)
  have y : (decode v w).time ≤ 3+D.length*((4+M^2*11)+5+6) := by
    refine (decode_le ..).trans ?_
    have := cfg.small
    gcongr
  unfold pass takePrice
  apply Pulse.fixed (array_val ..) t
  apply local_read
  apply after_time (n:=3) le_rfl
  apply Pulse.fixed (x:=width D.length) (by
    simp only [test_val,ref_val,Pulse.lt,decide_eq_true_eq,width]
    split <;> omega) (n:=3) (by rw [test_time];simp)
  apply Pulse.fixed c.1 c.2
  exact ⟨decode_val ..,y⟩

end
end FastLDMI.Global.Feed
