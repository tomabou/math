import FastLDMI.Tier.Weak.Schedule

/-! # A paired movement loses at most twice the width -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}


structure Travel (P : Book V K) (x y : Store V K) (L M : Polar.Change V K)
    (g : V → V) (t : Finset V) (p : V → ℤ) (b : ℕ) (A : Matrix V V K) : Prop where
  total : slide y.B * M = Polar.basis A * (slide x.B * L)
  unit : IsUnit A.det
  back : Respects x.q (fun i => y.q i + 2*b) A⁻¹
  loc : LocalTo g A
  low : ∀ i ∈ t, y.q i = p i
  other : ∀ i, P.mate i = i → i ∉ t → y.q i = x.q i
  row : ∀ i, P.mate i = i ∨ Idle g t i → ∀ j, A i j = (1 : Matrix V V K) i j
  col : ∀ i, P.mate i = i ∨ Idle g t i → ∀ j, A j i = (1 : Matrix V V K) j i
  price : ∀ i, Idle g t i → y.q i = x.q i
  root : ∀ i, Idle g t i → y.m i = x.m i
  stay : ∀ i, Idle g t i → x.m i = i → y.nodes i = x.nodes i
  base : ∀ i, Idle g t i → ∀ j, y.B i j = x.B i j

theorem twice (v : Respects x.q (fun i => y.q i + b) A)
    (w : Respects y.q (fun i => z.q i + b) B) :
    Respects x.q (fun i => z.q i + 2*b) (A*B) := by
  intro i j n
  rw [Matrix.mul_apply] at n
  obtain ⟨k,_,g⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨a,d⟩ := mul_ne_zero_iff.mp g
  have h := v a; have e := w d
  dsimp only at h e ⊢; omega

theorem idle {c : ℤ} (w : Idle g t i) : Idle g (group q t c) i :=
  fun j k => w j (member.mp k).1

theorem Schedule.pair (s : Schedule m δ P Y x L g t p b)
    (a : Effect P x y L M g (group x.q t 1) b A)
    (d : Effect P y z M N g (group x.q t 0) b B) :
    Travel P x z L N g t p b (B*A) := by
  refine ⟨?_,?_,?_,d.loc.mul a.loc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [d.total,a.total,← Matrix.mul_assoc,basis_mul]
  · rw [det_mul]; exact d.unit.mul a.unit
  · rw [Matrix.mul_inv_rev]; exact twice a.back d.back
  · intro i k
    by_cases u : x.q i % 2 = 0
    · have h := member.mpr ⟨k,u⟩
      rw [d.low i h,s.constant a h,s.move _ k]; omega
    have h : i ∈ group x.q t 1 := member.mpr ⟨k,by omega⟩
    rw [d.other i (s.single _ k) (by simp [u]),a.low i h,s.move _ k]; omega
  · intro i k t
    rw [d.other i k (by simp [t]),a.other i k (by simp [t])]
  · intro i k j
    simp [Matrix.mul_apply,d.row i (k.imp_right idle),Matrix.one_apply,a.row i (k.imp_right idle)]
  · intro i k j
    simp [Matrix.mul_apply,a.col i (k.imp_right idle),Matrix.one_apply,d.col i (k.imp_right idle)]
  · intro i k; rw [d.price i (idle k),a.price i (idle k)]
  · intro i k; rw [d.root i (idle k),a.root i (idle k)]
  · intro i k u
    rw [d.stay i (idle k) ((a.root i (idle k)).trans u),a.stay i (idle k) u]
  intro i k j; rw [d.base i (idle k),a.base i (idle k)]

end
end FastLDMI.Tier.Weak
