import Rank2.Merge.Step

/-! Scalar estimates for the dyadic recursion. A single upper bound M
is used for the long dimension throughout one tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
variable {M N : ℕ} {e D : ℝ}

theorem card_block (hs : s ≤ n) : Fintype.card (Block s c) ≤ (1+c)*n := by
  simp only [Block,Fintype.card_prod,Fintype.card_fin]
  rw [mul_comm (1+c)]
  exact Nat.mul_le_mul hs (by omega)

theorem card_slots (u r : ℕ) : Fintype.card (Slot u r) = u*((r+1)*(r+1)) := by
  simp [Slot]

theorem fork_nat (t w : ℕ) (hn : 0 < N) (hm : 0 < M) :
    forkW t M N w ≤ 110*(width t*M)*N + t*w := by
  have h₁ := Nat.le_mul_of_pos_left N hm
  have h₂ := Nat.mul_le_mul_left t (hn.trans_le h₁)
  unfold forkW width
  ring_nf at h₁ h₂ ⊢
  omega

theorem fork_scale (he : 1 < e) (_hD : 0 < D) (hn : 0 < N) (hm : 0 < M)
    (hw : (w:ℝ) ≤ D*M*(N:ℝ)^e) (t : ℕ) :
    (forkW t M N w:ℝ) ≤ (110+D)*(width t*M:ℝ)*(N:ℝ)^e := by
  apply le_trans (Nat.cast_le.mpr (fork_nat t w hn hm) : (forkW t M N w:ℝ) ≤ _)
  have ht : (t:ℝ) ≤ width t := by exact_mod_cast (show t ≤ width t by unfold width; omega)
  push_cast
  calc
    _ ≤ 110*((width t:ℝ)*M)*(N:ℝ)^e + width t*(D*M*(N:ℝ)^e) := by
      have := Fast.growing he.le hn
      gcongr
    _ = _ := by ring

theorem area_growth (hε : 0 < ε) (hm : 0 < M) :
    (width t:ℝ)*M ≤ ((width t:ℝ)*M)^(1+ε) := by
  have h₀ := Fast.growing (by linarith : (1:ℝ) ≤ 1+ε)
    (show 0 < width t*M by unfold width; positivity)
  simpa using h₀

def splitC (c : ℕ) (D e : ℝ) := (110+D)*((1+c:ℝ)*2)^e

theorem fork_work (he : 1 < e) (hε : 0 < ε) (hD : 0 < D) (hn : 0 < n) (hm : 0 < M)
    (hw : (w:ℝ) ≤ D*M*(((1+c)*(2*n):ℕ):ℝ)^e) (t : ℕ) :
    (forkW t M ((1+c)*(2*n)) w:ℝ) ≤
      ((width t:ℝ)*M)^(1+ε) * (splitC c D e * (n:ℝ)^e) := by
  apply le_trans (fork_scale he hD (by positivity) hm hw t)
  rw [show ((((1+c)*(2*n):ℕ):ℝ)) = (1+c:ℝ)*2*n by push_cast; ring,
    Real.mul_rpow (by positivity) (by positivity)]
  unfold splitC
  rw [mul_comm (110+D),mul_assoc ((width t:ℝ)*M) (110+D),← mul_assoc (110+D)]
  exact mul_le_mul_of_nonneg_right (area_growth hε hm) (by positivity)

theorem empty (d t c u r : ℕ) (F : ℕ → ℕ → ℕ) :
    ∃ p : Proc d t 0 c u r, Solves p 0 F := by
  refine ⟨.tab fun _ => .lit false,?_⟩
  intro K _ _ g b h z a hz ha
  refine ⟨Fin.elim0,?_,fun i => Fin.elim0 i,fun i => ?_⟩
  · refine ⟨funext fun i => Fin.elim0 i,?_,?_⟩ <;> simp [Code.run,Run.tab]
  · have he : (Fin.elim0 : Fin 0 → K) = (a i).1.1 := funext fun j => Fin.elim0 j
    rw [he]
    exact holds_self _ (ha i).1

end Rank2.Merge
