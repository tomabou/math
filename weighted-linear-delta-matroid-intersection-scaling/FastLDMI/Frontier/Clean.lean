import FastLDMI.Frontier.Rank

/-!
# Separating the distinguished row of a returned contact
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}
variable {r : V → K}

def clean (b : V) (W : Matrix V V K) := W - spoke b (-(W b))

def high (q : V → ℤ) (b : V) (l : ℤ) := grow (flipPrice q {b}) b l

omit [Fintype V] in
theorem high_at (q : V → ℤ) (b : V) (l : ℤ) : high q b l b = -q b + l := by
  simp [high,grow,flipPrice]

omit [Fintype V] in
theorem high_away (q : V → ℤ) (l : ℤ) {i : V} (e : i ≠ b) :
    high q b l i = q i - l := by
  simp [high,grow,flipPrice,e]

omit [Fintype V] in
theorem clean_alt (b : V) (a : Alt W) : Alt (clean b W) := by
  have c := spoke_alt b (-(W b))
  constructor
  · intro i
    rw [clean,Matrix.sub_apply,a.diag,c.diag,sub_zero]
  · intro i j
    rw [clean,Matrix.sub_apply,Matrix.sub_apply,a.skew i j,c.skew i j]
    ring

omit [Fintype V] in
theorem clean_here (b : V) (a : Alt W) (i : V) : clean b W b i = 0 := by
  simp [clean,spoke,vecMulVec_apply,a.diag]

omit [Fintype V] in
theorem clean_away {i j : V} (h : i ≠ b) (g : j ≠ b) (W : Matrix V V K) :
    clean b W i j = W i j := by
  rw [clean,Matrix.sub_apply,spoke_centered b _ i h j g,sub_zero]

omit [Fintype V] in
theorem decompose (b : V) (W : Matrix V V K) : spoke b (-(W b)) + clean b W = W := by
  rw [clean,add_sub_cancel]

omit [Fintype V] in
theorem clean_strict (a : Alt W) (e : Respects (-(high q b l)) (high q b l) W)
    (pos : 0 < l) : Strict q (clean b W) := by
  intro i j n
  have h : i ≠ b := by rintro rfl; exact n (clean_here _ a j)
  have g : j ≠ b := by
    rintro rfl
    exact n (by rw [(clean_alt _ a).skew,clean_here _ a,neg_zero])
  rw [clean_away h g] at n
  have u := e n
  rw [Pi.neg_apply,high_away _ _ h,high_away _ _ g] at u
  omega

omit [Fintype V] in
theorem row_weak (a : Alt W) (e : Respects (-(high q b l)) (high q b l) W) :
    ∀ i, W b i ≠ 0 → q b ≤ q i := by
  intro i g
  have n : i ≠ b := by rintro rfl; exact g (a.diag _)
  have u := e g
  rw [Pi.neg_apply,high_at,high_away _ _ n] at u
  omega

omit [Fintype V] in
theorem spoke_strict (z : r b = 0) (e : ∀ i, r i ≠ 0 → high q b l b ≤ high q b l i)
    (pos : 0 < l) : Strict q (spoke b (-r)) := by
  have hold (i : V) (n : r i ≠ 0) : 0 < q b + q i := by
    have g : i ≠ b := by rintro rfl; exact n z
    have u := e i n
    rw [high_at,high_away _ _ g] at u
    omega
  intro i j n
  by_cases h : i = b
  · subst i
    exact hold _ (fun k => n (by simp [spoke,vecMulVec_apply,z,k]))
  by_cases g : j = b
  · subst j
    rw [add_comm]
    exact hold _ (fun k => n (by simp [spoke,vecMulVec_apply,z,k]))
  exact (n (spoke_centered _ _ i h j g)).elim

theorem turn_decompose (b : V) (a : Alt W) :
    turn K {b} * slide W * turn K {b} = basis (fork b (W b)) * slide (clean b W) := by
  rw [← turn_spoke (a.diag b)]
  conv_rhs => rhs; rw [← turn_clear (clean_alt b a) (clean_here b a)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (turn K {b} * _),turn_twice,Matrix.mul_one,Matrix.mul_assoc (turn K {b}) (slide (spoke b (-W b))) (slide (clean b W)),
    slide_mul,decompose]

end
end FastLDMI.Polar.Frontier
