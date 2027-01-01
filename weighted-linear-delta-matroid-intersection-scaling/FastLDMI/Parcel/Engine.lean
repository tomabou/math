import FastLDMI.Batched.Price

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}

/-- The products can use any subrectangle of the chosen square. -/
structure Engine (T : MM.Seed) (K : Type) [Field K] (z d b : ℕ) : Prop where
  pos : 0 < d
  size : d ≤ z
  ok : ∀ {m k a : ℕ}, m ≤ z → a ≤ z → k ≤ d → ∀ (X : MM.Mat K m k) (Y : MM.Mat K k a),
    (T.run z X Y).value = MM.product X Y ∧ (T.run z X Y).cost ≤ b*z^2

structure Supply (T : MM.Seed) (K : Type) [Field K] (n β : ℕ) : Prop where
  pos : 0 < β
  use : ∀ d, 0 < d → d^2 ≤ n → Engine T K (d^2) d β

theorem supply {ε S U B F : ℝ} (g : MM.Realizes G ε S U B F) (p : 0 < β)
    (u : U*(n:ℝ)^ε ≤ β) (K : Type) [Field K] : Supply G.thin K n β := by
  refine ⟨p,?_⟩
  intro d t e
  have j : d ≤ d^2 := by rw [sq]; exact Nat.le_mul_of_pos_left d t
  refine ⟨t,j,?_⟩
  intro m k a l r f X Y
  have w (i : ℕ) : i ≤ ⌈(i:ℝ)^(1:ℝ)⌉₊ := by simp
  have y := (Nat.le_sqrt'.mpr (le_rfl : d^2 ≤ d^2)).trans (sqrt_dim _)
  have h := g.thin.valid (t.trans_le j) (l.trans (w _)) (r.trans (w _)) (f.trans y) X Y
  exact ⟨h.1,Nat.cast_le (α:=ℝ) |>.mp
    (h.2.trans (bound_shape g.positive.le g.thin.pos.le (t.trans_le j) e u))⟩

def right (J : Fin a → V) (Y : Fin k → Term V W K) :=
  fill (slots k) (slots a) fun i j => do
    let z ← read Y i
    let f ← snd z
    let b ← read J j
    read f b

theorem right_le (J : Fin a → V) (Y : Fin k → Term V W K) :
    (right J Y).time ≤ 6+k*(8+a*18) := by
  refine (fill_time _ _ (n:=14) ?_).trans (by simp)
  exact fun _ _ => le_rfl

def kernel (T : MM.Seed) (z : ℕ) (R : Fin m → W) (J : Fin a → V)
    (Y : Fin k → Term V W K) := do
  let x ← front R Y
  let y ← right J Y
  invoke (T.run z x y)

theorem kernel_ok (f : Engine T K z d β) (p : m ≤ z) (e : a ≤ z) (c : L.length ≤ d)
    (R : Fin m → W) (J : Fin a → V) (i : Fin m) (j : Fin a) :
    (kernel T z R J L.get).val i j = effects L (R i) (J j) := by
  rw [kernel,bind_val,bind_val,invoke_val,(f.ok p e c ..).1,effects_at]
  rfl

theorem kernel_le (f : Engine T K z d β) (p : m ≤ z) (e : a ≤ z) (c : k ≤ d)
    (R : Fin m → W) (J : Fin a → V) (Y : Fin k → Term V W K) :
    (kernel T z R J Y).time ≤ (80+β)*z^2 := by
  have i := c.trans f.size
  have y := f.pos.trans_le f.size
  rw [kernel,bind_time,bind_time,invoke_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (front_le ..) _)
    (Nat.add_le_add (Nat.add_le_add_right (right_le ..) _) (Nat.add_le_add_left
      (f.ok p e c (front R Y).val (right J Y).val).2 _)))
  nlinarith


end
end FastLDMI.Parcel
