import FastLDMI.Batched.Fuel

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}
variable {M : MM.Mat K m g.len}
variable {ε S T₀ B F : ℝ} {G : MM.Kernels} {β : ℕ}

theorem dense_le (f : Fuel G K n β) (u : Size v w C D n) (d : C.card ≤ D.card^4)
    (r : L.length ≤ C.card) (x : Matrix W V K) :
    (accumulate G.wide v w C C.card L x).time ≤ 6100*β*n*C.card*D.card := by
  have a := f.dense _ u.positive u.budget _ d
  apply le_trans (accumulate_le a u.budget u.rows u.ground r x)
  have h : 1 ≤ β*D.card := Nat.mul_pos f.pos (card_pos.mpr u.active)
  have z : (2000+4*(β*D.card))*((chunks C.card L).val.length+1) ≤ 6100*β*D.card := by
    apply le_trans (Nat.mul_le_mul_left _ (span_dense L u.positive r))
    rw [mul_assoc 6100];omega
  exact (Nat.mul_le_mul_right C.card (Nat.mul_le_mul_right n z)).trans (by exact le_of_eq (by ring))

theorem thin_le {c : ℕ} (f : Fuel G K n β) (u : Size v w C D n) (d : D.card^4 ≤ C.card)
    (r : L.length ≤ C.card) (y : L.length ≤ (40+10*c)*D.card^3) (x : Matrix W V K) :
    (accumulate G.thin v w C C.card.sqrt L x).time ≤
      85000*(c+1)*β*n*C.card*D.card := by
  have a := f.thin _ u.positive u.budget
  apply le_trans (accumulate_le a u.budget u.rows u.ground r x)
  have z := Nat.mul_le_mul
    (show 2000+4*β ≤ 2004*β by have := f.pos;omega)
    (span_thin L (card_pos.mpr u.active) d y)
  have e : 2004*β*((42+10*c)*D.card) ≤ 85000*(c+1)*β*D.card := by
    nlinarith [Nat.zero_le (β*D.card),Nat.zero_le (c*β*D.card)]
  exact (Nat.mul_le_mul_right C.card (Nat.mul_le_mul_right n (z.trans e))).trans
    (le_of_eq (by ring))


end
end FastLDMI.Batched
