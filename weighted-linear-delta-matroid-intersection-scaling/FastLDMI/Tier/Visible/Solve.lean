import FastLDMI.Tier.Visible.Required

/-! # One paid odd-family solve on the retained cells -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}
  {U : Polar.Change (Fin m) K}

variable [DecidableEq K]

omit [Fintype V] in
theorem solve_spec (z : Realizes g ε S₀ T₀ B₀ C₀) (p : Ready t e D F 0 G L)
    (d : Trial.Ordered F) (r : Trial.Tests e F L D) (h : k ≤ m) (w : GridSize m k+2 ≤ N)
    (a : N ≤ M₀^2) (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    let y := Trial.solve g e F G D
    Trial.Answers e F L D y.val ∧
      y.time ≤ Trial.cost B₀ C₀ ε N m k (D.card+(mandatory F k).card) u₀ M₀ mode := by
  have f := Pending.decode_alt p.approx
  obtain ⟨t,l⟩ := Trial.kernel z f d (p.lines r.lines) w a b mode
  simp only [Trial.solve,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,
    Trial.compile_val,Trial.project_val,Trial.cost]
  refine ⟨p.answers (Trial.answers f t),?_⟩
  have q := Trial.compile_time e F G D h
  have j := Trial.project_time e F (Odd.forest g.wide g.menu (Trial.questions e F G D)).value h
  linarith [show 0 < (m+1)^2 by positivity]

def solve (g : Kernels) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (G : Square K m k) := do
  let A ← scan t r e D F G
  Trial.solve g e F A D

theorem solved (z : Realizes g ε S₀ T₀ B₀ C₀) (d : Regular t F) (v : covered F H)
    {R : Matrix V V K} (l : Alt R) (p : Trial.Tests e F (Stream.result r e F R) D)
    (h : k ≤ m) (w : GridSize m k+2 ≤ N)
    (a : N ≤ M₀^2) (b : N ≤ u₀^4) (mode : Adapt.Mode) :
    let y := solve g t r e D F (middle t r e D F R)
    Trial.Answers e F (Stream.result r e F R) D y.val ∧
      y.time ≤ scanFee t r e D F H + 1 +
      Trial.cost B₀ C₀ ε N m k (D.card+(mandatory F k).card) u₀ M₀ mode := by
  obtain ⟨x,t⟩ := scan_spec d v r e D l
  obtain ⟨u,c⟩ := solve_spec z x d.nested p h w a b mode
  rw [solve]
  simp only [bind_val,bind_time]
  exact ⟨u,Nat.add_le_add (Nat.add_le_add_right t _) c⟩

end
end FastLDMI.Tier.Visible
