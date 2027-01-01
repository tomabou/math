import FastLDMI.TS2.Oracle.Batch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Oracle

open Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {m n k c l N C : ℕ} {A : PairTable m K}
    {α g : Labels m → K} {d : Finset (Fin m)} {w : Fin m → ℕ}
    {D : Finset (Labels m)} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K}

variable {h : Fin m → Fin m} {a : Axis (Fin m)} {i : Fin m} {y : Fin m → K}

variable {ω : Axis (Fin n)} {Z : Fin n → Labels m → K}
    {p : Strip.Rig (Fin n) (Labels m)}
    {X : Matrix (Fin n) (Fin m) K}

def pointer (h : Fin m → Fin m) (i : Labels m) := Pulse.view i (read h) ref

theorem pointer_val (h : Fin m → Fin m) (i : Labels m) :
    (pointer h i).val = Star.pointer h i := by cases i <;> rfl

theorem pointer_time (h : Fin m → Fin m) (i : Labels m) :
    (pointer h i).time ≤ 6 := by cases i <;> exact Nat.le_of_ble_eq_true rfl

def duplicate (u : Axis (Labels m)) (h : Fin m → Fin m) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) := do
  let e ← tab u (pointer h)
  let A ← Projection.clip u e B
  let α ← Projection.pull u e f
  Pulse.join A α

theorem duplicate_val (u : Axis (Labels m)) (s : Slots (Fin m)) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) :
    (duplicate u s.hub B f).val = (s.pair B,f ∘ Star.pointer s.hub) := by
  simp only [duplicate,bind_val,tab_val,pointer_val,Projection.clip_val,Projection.pull_val]
  rfl

theorem duplicate_time (u : Axis (Labels m)) (h : Fin m → Fin m) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) :
    (duplicate u h B f).time ≤ 21+u.len*(29+u.len*19) := by
  have a := tab_le u (pointer_time h)
  have b := Projection.clip_time u (tab u (pointer h)).val B
  have c := Projection.pull_time u (tab u (pointer h)).val f
  simp only [duplicate,bind_time,Pulse.join]
  linarith

abbrev Response (m n : ℕ) (K : Type) := (Fin n → Finset (Labels m)) × (Fin n → Fin m → K)

def run [DecidableEq K] (p : Strip.Rig (Fin n) (Labels m)) (a : Axis (Fin m))
    (t : Ask m n K) (h : Fin m → Fin m) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) (w : Fin m → ℕ) : Pulse (Response m n K) := do
  let r ← duplicate p.u h B f
  let A ← Pulse.fst r
  let α ← Pulse.snd r
  let Q ← t A α w
  let X ← gather p a h A α Q
  Pulse.join Q X

def fee (c C N l T : ℕ) := c + (Strip.rate C l+220)*N^2*T

theorem run_ok [DecidableEq K] {t : Ask m n K} {u : (Fin m → ℕ) → Prop} {b : ℕ}
    (g : Strip.Limit p K N C) (v : Valid t b c u) (h : s.Total B f)
    (e : u w) (r : ∀ i, w i ≤ b) (a : Axis (Fin m)) :
    let Y := run p a t s.hub B f w
    Batch s B f w Y.val.1 (Matrix.of Y.val.2) ∧ Y.time ≤ fee c C N p.l p.T := by
  obtain ⟨a₁,k₁⟩ := v.call (Projection.legal h) (f ∘ Star.pointer s.hub) w e r
  obtain ⟨a₂,k₂⟩ := gather_ok g h a₁ a
  have j := duplicate_time p.u s.hub B f
  simp only [run,bind_time,bind_val,duplicate_val,Pulse.fst,Pulse.snd,Pulse.join]
  refine ⟨a₂,?_⟩
  have x : p.u.len ≤ N := (Strip.axis p.u p.α).le.trans g.axes
  have y : n ≤ N := by simpa using (Strip.dimension p.δ).le.trans g.rows
  have z : m ≤ N := by
    rw [Axis.length_eq] at x
    simp [Recursive.Labels] at x
    omega
  have q : 0 < N := g.positive
  have b₁ := Nat.le_mul_of_pos_right (N^2) g.pos
  have b₂ : N ≤ N^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ q
  have b₃ := Nat.mul_le_mul x x
  have b₄ := Nat.mul_le_mul y z
  unfold fee
  linarith

end Oracle

end
end FastLDMI.TS2
