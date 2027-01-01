import FastLDMI.Frontier.Conjugate

/-!
# Entrywise forms of the skew correction

A basis update changes one row of the linear part and each entry of the
alternating part by two products. No dense inverse or matrix product is
needed to maintain this record.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}
variable {r : V → K}

def adjust (b : V) (r : V → K) (W : Matrix V V K) :=
  W - vecMulVec r (W b) + vecMulVec (W b) r

theorem fork_row (b : V) (r : V → K) (L : Matrix V V K) (i j : V) :
    (fork b r * L) i j = L i j + if b = i then ∑ k, r k * L k j else 0 := by
  have e := congrFun (fork_mv b r (L.col j)) i
  change (fork b r * L) i j = L i j + (∑ k, r k * L k j) * Star.unitVec K b i at e
  simpa [Star.delta] using e

theorem fork_column (b : V) (r : V → K) (L : Matrix V V K) (i j : V) :
    ((fork b r)ᵀ * L) i j = L i j + L b j * r i :=
  congrFun (fork_back b r (L.col j)) i

theorem right_fork (b : V) (r : V → K) (L : Matrix V V K) (i j : V) :
    (L * fork b r) i j = L i j + L i b * r j := by
  change (L * fork b r)ᵀ j i = _
  rw [transpose_mul,fork_column]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem adjust_cell (b : V) (r : V → K) (W : Matrix V V K) (i j : V) :
    adjust b r W i j = W i j - r i * W b j + W b i * r j := rfl

theorem adjust_eq (z : r b = 0) (alt : Alt W) :
    adjust b r W = ((fork b r)⁻¹)ᵀ * W * (fork b r)⁻¹ := by
  ext i j
  rw [adjust_cell,fork_inverse z,right_fork,fork_column,fork_column,alt.diag,
    alt.skew i b,Pi.neg_apply,Pi.neg_apply]
  ring

omit [Fintype V] [DecidableEq V] in
theorem adjust_alt (b : V) (r : V → K) (alt : Alt W) : Alt (adjust b r W) := by
  constructor
  · intro i
    rw [adjust_cell,alt.diag]
    ring
  · intro i j
    rw [adjust_cell,adjust_cell,alt.skew i j]
    ring

omit [Fintype V] [DecidableEq V] in
theorem Strict.add (g : Strict q W) (h : Strict q B) : Strict q (W+B) := by
  intro i j n
  by_cases e : W i j = 0
  · exact h (i:=i) (j:=j) (fun w => n (by simp [e,w]))
  · exact g e

omit [Fintype V] [DecidableEq V] in
theorem Strict.adjustment (e : ∀ i, r i ≠ 0 → q b ≤ q i)
    (g : Strict q W) : Strict q (adjust b r W) := by
  intro i j n
  by_contra! bad
  have z : W i j = 0 := by by_contra h; exact (g h).not_ge bad
  have left : r i * W b j = 0 := by
    by_cases x : r i = 0
    · simp [x]
    have y := e i x
    have w : W b j = 0 := by by_contra h; have := g h; omega
    simp [w]
  have right : W b i * r j = 0 := by
    by_cases x : r j = 0
    · simp [x]
    have y := e j x
    have w : W b i = 0 := by by_contra h; have := g h; omega
    simp [w]
  exact n (by rw [adjust_cell,z,left,right,sub_zero,add_zero])

omit [Fintype V] [DecidableEq V] in
theorem alt_sum (g : Alt W) (h : Alt B) : Alt (W+B) := by
  constructor
  · intro i; simp [g.diag,h.diag]
  · intro i j; rw [Matrix.add_apply,Matrix.add_apply,g.skew i j,h.skew i j,neg_add]

end
end FastLDMI.Polar.Frontier
