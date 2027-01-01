import FastLDMI.Platter.Read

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

variable {j₀ : Fin b → V} {z₀ : Spoke.Cell V K} [DecidableEq K]

def repair (v : Axis V) (r : V ≃ Fin n) (q : Arithmetic ε) (p : MM.Bank) (N : ℕ)
    (e : Fin b → V) (price : V → ℤ) (z : Spoke.Cell V K)
    (A : Matrix V V K) (B : Sq K b) := do
  let a ← original v (slots b) e price z
  let t ← matrix q p N a B
  multiply v r p N e A t

def factor (f γ N : ℕ) (q : Arithmetic ε) :=
  400+Grid.invert q N+2*f+600*(γ+1)*(largeLimit N+2)

theorem side (u : M^2 ≤ 4*N) (d : Grid.Eligible N b w) : M*b ≤ 2*N*w := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul u d.scale).trans_eq (by ring)

private theorem funds (u : M^2 ≤ 4*N) (l : 0 < M) (d : Grid.Eligible N b w) :
    Spoke.fee γ ((largeLimit N+1)*M)*b ≤ 600*(γ+1)*(largeLimit N+2)*N*w := by
  have a : (largeLimit N+1)*M+1 ≤ (largeLimit N+2)*M := by nlinarith
  unfold Spoke.fee
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b a)).trans
  rw [mul_assoc (largeLimit N+2)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (side u d))).trans_eq (by ring)

theorem fit (u : M^2 ≤ 4*N) (l : 0 < M) (d : Grid.Eligible N b w) (z : n ≤ N) :
    13+b*(32+n*11+b*34+Spoke.fee γ ((largeLimit N+1)*M)*b)+1+
      ((Grid.invert q N+f+5)*N*b*w+1+(f+300)*N*b*w) ≤ factor f γ N q*N*b*w := by
  have h := Nat.mul_le_mul_left b (funds (γ:=γ) u l d)
  unfold factor
  nlinarith only [h,cheap z d le_rfl,cheap d.fits d le_rfl,cheap (show 1 ≤ N from d.pos) d le_rfl,
    cheap (show 1 ≤ N from d.pos) d (show 1 ≤ b from d.positive),Nat.zero_le (N*b*w)]

theorem repair_ok (v : Axis V) (r : V ≃ Fin n) (q : Arithmetic ε)
    (u : M^2 ≤ 4*N) (l : 0 < M) (d : Grid.Eligible N b w) (g : n ≤ N)
    (k : Grid.Program p N f) (s : Surface P All x L) (alt : Alt P.mat)
    (t : Span (region All x.m h) j₀) (j : Fin b) (head : j₀ j = h)
    (a : Badge.Solved P (region All x.m h) h x.q L Y')
    (z : Spoke.Fits γ ((largeLimit N+1)*M) (part univ x.m h) h Y' z₀)
    (old : Showing P x L Y) (eq : Agree x.m h Y Y') (site : Site P x L h W) :
    (repair v r q p N j₀ x.q z₀ (board x Y) (W.grade.submatrix j₀ j₀)).Ensures
      (· = board x (patch x.m h Y W)) (factor f γ N q*N*b*w) := by
  have b₀ := original_ok v (slots b) t a z
  rw [slots_len,size_axis v r] at b₀
  have y : Y'.grade.submatrix j₀ j₀ = Y.grade.submatrix j₀ j₀ :=
    Matrix.ext fun i j => (congrFun (eq _ (t.mem i).2).2.2.2.2 (j₀ j)).symm
  obtain ⟨br,_⟩ := a.correct t j head
  have o := matrix_ok q d k _ (W.grade.submatrix j₀ j₀)
    (show Free (Y'.grade.submatrix j₀ j₀) univ from br.free)
  unfold repair
  apply Ensures.mono _ (fit u l d g)
  apply Pulse.fixed b₀.1 b₀.2
  apply o.then_do
  intro T j
  rw [y] at j
  exact multiply_ok v r g d k t.inj (update t old site s alt j)

end
end FastLDMI.Platter
