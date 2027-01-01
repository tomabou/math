import FastLDMI.Batched.Group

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

theorem rows_bound {t m a n b : ℕ} (p : 1 ≤ a) (c : a ≤ n) (y : m ≤ 3*n)
    (z : a*t ≤ m+a) :
    25+50*m+1+(3+t*(7+(300+b)*a^2)) ≤ (1500+4*b)*n*a := by
  have r : a*t ≤ 4*n := by omega
  have t₀ : t ≤ 4*n := (Nat.le_mul_of_pos_left t p).trans r
  have k : (300+b)*a*(a*t) ≤ (300+b)*a*(4*n) := Nat.mul_le_mul_left _ r
  have u := Nat.le_mul_of_pos_right n p
  nlinarith

def rowPass (T : MM.Seed) (g : Rack.Guide V) (w : Axis W) (L : List (Term V W K))
    (x : Matrix W V K) := do
  let u ← chunks g.len w.indices
  rows T g L u x

theorem rowPass_val (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (w : Axis W) (e : L.length ≤ d) (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (rowPass T g w L x).val i j = x i j + effects L i j := by
  rw [rowPass,bind_val,a.length]
  have y := groups w.indices (h.dim.trans_le h.small)
  rw [rows_val a h e y.bound (by rw [y.flat];exact w.nodup) x i k,y.flat,if_pos (w.contains i)]

theorem rowPass_le (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (c : C.card ≤ n) (p : w.len ≤ 3*n) (e : L.length ≤ d) (x : Matrix W V K) :
    (rowPass T g w L x).time ≤ (1500+4*b)*n*C.card := by
  have y := h.dim.trans_le h.small
  have u := groups w.indices y
  rw [rowPass,bind_time,a.length,rows]
  exact (Nat.add_le_add (Nat.add_le_add_right (chunks_le ..) _)
    (roll_on _ _ _ (fun i k => group_le a h (u.bound _ k) e))).trans
      (rows_bound y c p u.cost)


end
end FastLDMI.Batched
