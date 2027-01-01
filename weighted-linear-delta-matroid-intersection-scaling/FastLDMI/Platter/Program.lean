import FastLDMI.Platter.Slope

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global
noncomputable section
variable {K : Type} [Field K]
    {N M R γ b c t n f : ℕ} {ε : ℝ}

open OAI.LinearAlgebra.MatrixExponent
namespace Grid
open MM MM.Schur Pulse
variable {r w : ℕ} {p : MM.Bank}

def run (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) := do
  let _ ← ref p.steps
  let i ← choose p.steps N b
  let s ← Pulse.read p.seeds i
  let m ← invoke (s.run N A B)
  ref (Matrix.of m)

def Program (p : MM.Bank) (N f : ℕ) : Prop :=
  ∀ {K : Type} [Field K] {n b w : ℕ}, n ≤ N → Eligible N b w →
    ∀ (A : Rect K n b) (B : Sq K b),
      (run p N A B).Ensures (· = A*B) (f*N*b*w)

theorem bill (d : Eligible N b w) (g : n ≤ N) (l : 0 < ε) (s : 1/(p.steps:ℝ) ≤ ε/4)
    {C : ℝ} {fee : Fin (p.steps+1) → ℝ} (bound : ∀ j, fee j ≤ C)
    (h : ∀ j : Fin (p.steps+1),
      let x := width p.steps j.val
      Certified (p.seeds j) 1 x x (Rectangle.U 1 x x+ε/2) (fee j))
    (A : Rect K n b) (B : Sq K b) :
    (run p N A B).Ensures (· = A*B) ((30+15*p.steps+⌈C*(N:ℝ)^ε⌉₊)*N*b*w) := by
  let j := (choose p.steps N b).val
  let x := width p.steps j.val
  obtain ⟨y,z⟩ := width_range p.pos (show j.val ≤ p.steps by omega)
  obtain ⟨t,q⟩ := choose_ok p.pos d.fits d.positive
  have m : n ≤ ⌈(N:ℝ)^(1:ℝ)⌉₊ := by simpa using g
  have u : b ≤ ⌈(N:ℝ)^x⌉₊ := Nat.cast_le.mp (t.trans (Nat.le_ceil _))
  obtain ⟨v,a⟩ := (h j).valid d.pos m u u A B
  have l₀ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from d.pos)
  have e := d.estimate y z l (q.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le l₀ s) (by positivity)))
  have f : ((p.seeds j).run N A B).cost ≤ ⌈C*(N:ℝ)^ε⌉₊*N*b*w := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply a.trans
    calc
      _ ≤ C*((N:ℝ)^ε*N*b*w) := mul_le_mul (bound _) e (by positivity)
        ((h j).pos.le.trans (bound _))
      _ = C*(N:ℝ)^ε*N*b*w := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  constructor
  · change Matrix.of ((p.seeds j).run N A B).value = _
    rw [v]
    ext
    rw [Matrix.mul_apply]
    rfl
  have t := choose_time p.steps N b
  change 1+1+((choose p.steps N b).time+1+(3+1+(1+((p.seeds j).run N A B).cost+1+1))) ≤ _
  have k : 30+15*p.steps ≤ (30+15*p.steps)*N*b*w :=
    ((Nat.le_mul_of_pos_right _ d.pos).trans (Nat.le_mul_of_pos_right _ d.positive)).trans
      (Nat.le_mul_of_pos_right _ d.width)
  rw [add_mul,add_mul,add_mul]
  omega

theorem available (l : 0 < ε) :
    ∃ p f, Series f ε ∧ ∀ N, Program p N (f N) := by
  obtain ⟨r,a⟩ := exists_nat_gt (4/ε)
  have z : 0 < r := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 4/ε) a)
  have s : 1/(r:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < r)]
    linarith [(div_lt_iff₀ l).mp a]
  have t (j : Fin (r+1)) :
      ∃ k C, Certified k 1 (width r j.val) (width r j.val)
        (Rectangle.U 1 (width r j.val) (width r j.val)+ε/2) C := by
    have b := (width_range z (show j.val ≤ r by omega)).1
    exact MM.rectangular (by norm_num) b b (half_pos l)
  choose k fee h using t
  let C := ∑ j, fee j
  have b : 0 ≤ C := sum_nonneg fun i _ => (h i).pos.le
  have g (j : Fin (r+1)) : fee j ≤ C := Finset.single_le_sum
    (f:=fee) (fun i _ => (h i).pos.le) (mem_univ j)
  refine ⟨⟨r,z,k⟩,_,(Series.ceiling b l.le).initial (30+15*r),?_⟩
  intro N K _ n b w a d A B
  exact bill (p:=⟨r,z,k⟩) d a l s g h A B

end Grid

end
end FastLDMI.Platter
