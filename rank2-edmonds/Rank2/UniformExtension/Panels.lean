import Rank2.UniformExtension.Seven
import Rank2.Extension.Adapter

/-! Generate the two small kernels used by the spectral splitting
simulation. Their construction cost is included, both for the
literal multiplication table and for all elimination programs. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

open UniformMM
variable {n : ℕ}

structure Panels (n : ℕ) where
  mul : UniformMM.Product n n n
  inv : UniformElim.Solve n n

def panels (n : ℕ) : Panels n :=
  ⟨blocks.build n n n n, UniformElim.build blocks n n n⟩

def Panels.code (q : Panels n) : Extension.Kernels (Fin n) := ⟨q.mul.code,q.inv.code⟩

def Panels.budget (q : Panels n) := q.mul.work+q.inv.work+27*(n*n)+100

theorem panels_ready :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ w,
      Extension.Ready (panels n).code w ∧ (panels n).budget+w ≤ C*n^3 := by
  obtain ⟨c,_,hc⟩ := blocks_speed
  obtain ⟨d,_,hd⟩ := UniformElim.of_square (by norm_num) hc
  obtain ⟨e,he⟩ := exists_nat_ge d
  refine ⟨c+e+142,?_⟩
  intro n hn
  have h : n ≤ MM.side n 1 := by simp [MM.side]
  obtain ⟨u,hp,hu⟩ := hc n hn n n n h h h
  obtain ⟨t,hg,ht⟩ := hd n hn n n le_rfl le_rfl
  refine ⟨_,Extension.ready (k:=(panels n).code) (by simpa using hn) hp hg,?_⟩
  have ht' := ht.trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht' hu
  have hu' : (panels n).mul.work+u ≤ c*n^3 := by
    change (blocks.build n n n n).work+u ≤ _
    exact_mod_cast hu
  have hg' : (panels n).inv.work+t ≤ e*n^3 := by
    change (UniformElim.build blocks n n n).work+t ≤ _
    exact_mod_cast ht'
  have ha : n*n ≤ n^3 := by
    rw [←pow_two]
    exact Nat.pow_le_pow_right hn (by decide)
  have hb : 1 ≤ n^3 := one_le_pow₀ hn
  rw [Fintype.card_fin,add_mul,add_mul]
  unfold Panels.budget
  omega

end Rank2.UniformExtension
