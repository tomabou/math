import NR15.Root.HighProbe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

variable {I K : Type}
structure Halo (I K : Type) where
  d : Gap I
  level : I → ℕ
  site : I → K
  common : ∀ i j, 0 < level i → 0 < level j → site i = site j → d.val i j = 0

namespace Halo
variable (a : Halo I K) {t b : ℕ} {i j : I}

def rem (b : ℕ) (i : I) := ((min b (a.level i) : ℕ) : ℤ)

def toll (b : ℕ) (i j : I) :=
  a.d.val i j + if a.site i = a.site j then |a.rem b i - a.rem b j| else a.rem b i + a.rem b j

def color (b : ℕ) (i : I) :=
  (a.d.val i,a.rem b i,if 0 < a.rem b i then some (a.site i) else none)

theorem zero {b : ℕ} : a.toll b i j ≤ 0 ↔ a.color b i = a.color b j := by
  have u := a.d.nn i j
  unfold toll color
  simp only [Prod.mk.injEq]
  constructor
  · intro v
    have p : a.d.val i j = 0 ∧ a.rem b i = a.rem b j ∧ (0 < a.rem b i → a.site i = a.site j) := by
      unfold rem at *
      by_cases eq : a.site i = a.site j
      · rw [ite_eq_left eq,abs_eq_max_neg] at v
        exact ⟨by omega,by omega,fun _ => eq⟩
      rw [ite_eq_right eq] at v;omega
    rw [p.2.1]
    exact ⟨funext (Gap.congr p.1),rfl,by split_ifs with e;rw [p.2.2 (p.2.1 ▸ e)];rfl⟩
  intro v
  rw [v.1,a.d.self,v.2.1,sub_self,abs_zero,zero_add]
  by_cases w : 0 < a.rem b j
  · have l := v.2.2
    rw [v.2.1,ite_eq_left w,ite_eq_left w,Option.some.injEq] at l
    rw [ite_eq_left l]
  · split_ifs <;> omega

theorem congr (a : Halo I K) (z : a.color b i = a.color b j) (k : I) :
    a.toll b i k = a.toll b j k := by
  simp only [color,Prod.mk.injEq] at z
  rw [toll,toll,z.1,z.2.1]
  by_cases v : 0 < a.rem b j
  · have e := z.2.2
    rw [z.2.1,ite_eq_left v,ite_eq_left v,Option.some.injEq] at e
    rw [e]
  have k₁ : 0 ≤ a.rem b k := by unfold rem;omega
  have z₁ : a.rem b j = 0 := by unfold rem at *;omega
  simp [z₁,abs_of_nonneg k₁]

theorem symm (a : Halo I K) (b : ℕ) (i j : I) : a.toll b i j = a.toll b j i := by
  rw [toll,toll,a.d.symm,abs_sub_comm,add_comm (a.rem b i)]
  simp [eq_comm]

theorem sub (e : t ≤ b) (i j : I) : a.toll t i j ≤ a.toll b i j := by
  unfold toll rem
  split
  · rw [add_le_add_iff_left]
    simp only [abs_eq_max_neg]
    omega
  omega

theorem still (z : a.color b i = a.color b j) (e : t ≤ b) :
    a.color t i = a.color t j := (a.zero).mp ((a.sub e _ _).trans ((a.zero).mpr z))

theorem rem_eq (z : a.color b i = a.color b j) (x : b ≤ a.level i) : b ≤ a.level j := by
  have h : a.rem b i = a.rem b j := congrArg (fun k => k.2.1) z
  unfold rem at h; omega

theorem fixed (a : Halo I K) (i j : I) : a.toll 0 i j = a.d.val i j := by simp [toll,rem]

end Halo
end NR15.Root.High
