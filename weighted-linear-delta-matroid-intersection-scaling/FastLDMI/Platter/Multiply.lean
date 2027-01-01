import FastLDMI.Platter.Scatter
import FastLDMI.Platter.Inverse

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Pulse MM.Schur Redo
variable {p : MM.Bank} {q : Arithmetic ε} {w : ℕ} {r : V ≃ Fin n}
    {Y' W : Badge.Info V K}

variable {j₀ : Fin b → V} {T : Sq K b}

def multiply (v : Axis V) (r : V ≃ Fin n) (p : MM.Bank) (N : ℕ) (e : Fin b → V)
    (A : Matrix V V K) (T : Sq K b) := do
  let B ← pack r e A
  let C ← flip (slots b) (slots b) T
  let H ← Grid.run p N B C
  let Z ← restore v r H
  scatter v (slots b) e A Z

theorem back (r : V ≃ Fin n) (e : Fin b → V) (A : Matrix V V K) (T : Sq K b) :
    (A.submatrix r.symm e * Tᵀ).submatrix r id = A.submatrix id e * Tᵀ := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_submatrix]
  have z : r.symm ∘ r = id := funext r.symm_apply_apply
  rw [z]
  rfl

theorem size_axis (v : Axis V) (r : V ≃ Fin n) : v.len = n := by
  rw [Axis.length_eq,Fintype.card_congr r,Fintype.card_fin]

theorem cheap {x y : ℕ} (a : x ≤ N) (d : Grid.Eligible N b w) (h : y ≤ b) :
    x*y ≤ N*b*w := (Nat.mul_le_mul a h).trans (Nat.le_mul_of_pos_right _ d.width)

private theorem enough (z : n ≤ N) (d : Grid.Eligible N b w) (f : ℕ) :
    6+n*(8+b*21)+1+(6+b*(8+b*11)+1+(f*N*b*w+1+(6+n*(8+b*15)+1+
      (30*(n+1)*(b+1)+30*n*b)))) ≤ (f+300)*N*b*w := by
  have a : 1 ≤ b := d.positive
  have l : 1 ≤ N := d.pos
  nlinarith only [cheap z d le_rfl,cheap z d a,cheap l d le_rfl,cheap l d a,cheap d.fits d le_rfl,
    Nat.zero_le (N*b*w)]

theorem multiply_ok (v : Axis V) (r : V ≃ Fin n) (z : n ≤ N)
    (d : Grid.Eligible N b w) (k : Grid.Program p N f)
    (l : Function.Injective j₀) (u : Update j₀ A ((A.submatrix id j₀)*Tᵀ) B) :
    (multiply v r p N j₀ A T).Ensures (· = B) ((f+300)*N*b*w) := by
  have x := pack_ok r j₀ A
  have h := flip_time (slots b) (slots b) T
  rw [slots_len] at h
  have m := k z d (A.submatrix r.symm j₀) Tᵀ
  have y := restore_ok v r (A.submatrix r.symm j₀ * Tᵀ)
  rw [back,size_axis v r] at y
  have b' := scatter_ok l u v (slots b)
  rw [size_axis v r,slots_len] at b'
  unfold multiply
  apply Ensures.mono _ (enough z d f)
  apply Pulse.fixed x.1 x.2
  apply Pulse.fixed (flip_val ..) h
  apply Pulse.fixed m.1 m.2
  apply Pulse.fixed y.1 y.2
  exact b'

variable [DecidableEq K]

def matrix (q : Arithmetic ε) (p : MM.Bank) (N : ℕ) (A B : Sq K b) := do
  let r ← ref q.kernels
  let s ← ref r.wide
  let G ← invoke (generalized s A)
  Grid.run p N B G

theorem matrix_ok (q : Arithmetic ε) (d : Grid.Eligible N b w) (k : Grid.Program p N f)
    (A B : Sq K b) (h : Free A univ) :
    (matrix q p N A B).Ensures (fun T => T*A = B) ((Grid.invert q N + f + 5)*N*b*w) := by
  let G := generalized q.kernels.wide A
  have t := k d.fits d B G.value
  have j : 1+G.cost ≤ Grid.invert q N*N*b*w :=
    (Nat.add_le_add_left (generalized_le q.valid.schur.good A) _).trans (d.inverseCost q)
  have a := Grid.undo h (generalized_profile q.valid.schur.good A)
  constructor
  · change (Grid.run p N B G.value).val * A = B
    rw [t.1,Matrix.mul_assoc]
    exact (congrArg (B * ·) a).trans (Matrix.mul_one _)
  change 1+1+(1+1+(1+G.cost+1+(Grid.run p N B G.value).time)) ≤ _
  have l := cheap (show 1 ≤ N from d.pos) d (show 1 ≤ b from d.positive)
  nlinarith only [j,l,t.2]

end
end FastLDMI.Platter
