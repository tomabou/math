import FastLDMI.Batched.Shape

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

theorem kernels (f : MM.Realizes G ε S T₀ B F) (p : 1 ≤ β)
    (s : S*(n:ℝ)^ε ≤ β) (u : T₀*(n:ℝ)^ε ≤ β) (K : Type) [Field K] :
    Fuel G K n β := by
  have w (j : ℕ) : j ≤ ⌈(j:ℝ)^(1:ℝ)⌉₊ := by simp
  refine ⟨p,?_,?_⟩
  · intro a d c
    refine ⟨Nat.sqrt_pos.mpr d,Nat.sqrt_le_self _,?_⟩
    intro m k e l X Y
    have g := f.thin.valid d (e.trans (w _)) (w _) (l.trans (sqrt_dim _)) X Y
    exact ⟨g.1,Nat.cast_le (α:=ℝ) |>.mp
      (g.2.trans (bound_shape f.positive.le f.thin.pos.le d c u))⟩
  intro a d c k t
  refine ⟨d,le_rfl,?_⟩
  intro m q e l X Y
  have g := f.wide.valid d (e.trans (w _)) (w _) (l.trans (w _)) X Y
  exact ⟨g.1,Nat.cast_le (α:=ℝ) |>.mp
    (g.2.trans (bound_thick f.positive.le f.wide.pos.le d c s t))⟩

theorem span_dense (l : List α) (v : 0 < a) (r : l.length ≤ a) :
    (chunks a l).val.length+1 ≤ 3 := by
  have z := (groups l v).cost
  have y : a*(chunks a l).val.length ≤ a*2 := by omega
  have := Nat.le_of_mul_le_mul_left y v
  omega

theorem span_thin {c : ℕ} (l : List α) (h : 0 < k) (p : k^4 ≤ a)
    (r : l.length ≤ (40+10*c)*k^3) :
    (chunks (Nat.sqrt a) l).val.length+1 ≤ (42+10*c)*k := by
  have y : k^2 ≤ Nat.sqrt a := Nat.le_sqrt'.mpr (by rw [← pow_mul];exact p)
  have v : 0 < Nat.sqrt a := (pow_pos h 2).trans_le y
  have z := (groups l v).cost
  have q : l.length ≤ (40+10*c)*k*a.sqrt :=
    r.trans ((le_of_eq (by ring : (40+10*c)*k^3 = (40+10*c)*k*k^2)).trans
      (Nat.mul_le_mul_left _ y))
  apply Nat.le_of_mul_le_mul_left _ v
  nlinarith [Nat.le_mul_of_pos_left a.sqrt h]


end
end FastLDMI.Batched
