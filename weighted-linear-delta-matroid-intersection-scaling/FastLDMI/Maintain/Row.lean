import FastLDMI.Arbor.Form

/-!
# A simultaneous sparse substitution on any number of disjoint blocks

The row may also be negative, for undoing an expired branch.
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Motion.Decision
open Polar Arbor Star
noncomputable section
variable {V U K : Type} [Field K] [DecidableEq V] [Fintype V]
  [Fintype U] [DecidableEq U]
  {A B L : Matrix V V K} {d : Decision V K} {h i j : V} {C : V → Prop}
  {e : U → V} {k : U} {m : V → V}

def Coherent (d : Decision V K) := ∀ i, d.group (d.group i) = d.group i

namespace Coherent
variable (w : Coherent d)
include w

theorem square : d.mix * d.mix = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  simp only [mix,of_apply,rate]
  split_ifs <;> simp <;> grind [Coherent]

theorem unit : IsUnit d.forward.det := by
  apply IsUnit.of_mul_eq_one _ (b := d.back.det)
  rw [← det_mul,forward,back,Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    w.square,sub_zero,sub_add_cancel,det_one]

theorem inv : d.forward⁻¹ = d.back := by
  apply Matrix.inv_eq_right_inv
  rw [forward,back,Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,w.square,
    sub_zero,sub_add_cancel]

omit [Fintype V] in
theorem localMix : LocalTo d.group d.mix := by
  intro i j n
  have y : d.group j = i := by by_contra t; exact n (by simp [mix,t])
  rw [← y,w j]

omit [Fintype V] in
theorem localForward : LocalTo d.group d.forward := (LocalTo.one _).add w.localMix

omit [Fintype V] in
theorem localBack : LocalTo d.group d.back := by
  rw [back,sub_eq_add_neg]
  exact (LocalTo.one _).add w.localMix.neg

theorem update (A L : Matrix V V K) :
    Table.inBasis (d.forward * L) A = d.transformed (Table.inBasis L A) := by
  rw [inBasis_mul,Table.inBasis,transformed,w.inv]

theorem congr (g : d.group i ≠ d.group j)
    (p : ∀ a b, d.group a ≠ d.group b → A a b = B a b) :
    d.transformed A i j = d.transformed B i j := by
  rw [Code.sparse,Code.sparse,p _ _ g,p i (d.group j) (by rw [w]; exact g),
    p (d.group i) j (by rw [w]; exact g),p (d.group i) (d.group j) (by rw [w,w]; exact g)]

omit [Fintype V] in
theorem fan_piece (s : Span (fun i => d.group i = h) e)
    (z : e k = h) (n : d.row h = 1) :
    d.forward.submatrix e e = fan k (d.row ∘ e) := by
  ext i j
  simp only [forward,submatrix_apply,add_apply,mix,of_apply,s.mem j,rate,
    one_apply,← z,s.inj.eq_iff]
  by_cases u : i = k
  · subst i
    rw [fan,updateRow_self]
    by_cases v : k = j
    · subst j; simp [z,n]
    simp [v]
  rw [fan,updateRow_ne u,one_apply]
  simp [Ne.symm u]

theorem retouch (n : d.row h = 1) (L : Matrix V V K) :
    Retouch (fun i => d.group i = h) h d.row (d.forward * L) L := by
  intro U _ _ e s k z
  rw [(w.localForward.border h).left s,w.fan_piece s z n]

omit [Fintype V] in
theorem back_piece {f : V → K} (s : Span (fun i => d.group i = h) e)
    (z : e k = h) (n : f h = 1)
    (p : ∀ j, d.group j = h → d.row j = -f j) :
    d.back.submatrix e e = fan k (f ∘ e) := by
  ext i j
  simp only [back,submatrix_apply,sub_apply,mix,of_apply,s.mem j,rate,p _ (s.mem j),
    one_apply,← z,s.inj.eq_iff]
  by_cases u : i = k
  · subst i
    rw [fan,updateRow_self]
    by_cases v : k = j
    · subst j; simp [z,n]
    simp [v]
  rw [fan,updateRow_ne u,one_apply]
  simp [Ne.symm u]

end Coherent

theorem unchanged (w : Coherent d) (z : ∀ j, d.group j = d.group i → d.row j = 0)
    (L : Matrix V V K) (j : V) : (d.forward * L) i j = L i j := by
  rw [forward,Matrix.add_mul,Matrix.one_mul,add_apply,Matrix.mul_apply]
  suffices p : ∀ k, d.mix i k = 0 by simp [p]
  intro k
  by_cases v : d.group k = i
  · have m := z k (by rw [← v,w])
    simp [mix,v,rate,m]
  simp [mix,v]

end
end FastLDMI.Motion.Decision
