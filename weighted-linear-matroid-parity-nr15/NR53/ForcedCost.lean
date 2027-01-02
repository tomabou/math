import NR53.RowCopy

/-! Trial i cannot use its own dummy twice. On a selection excluding
it, reinserting that pair turns the copied row into the designated
second gate. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {S : Finset U} {r z : I → F}

section
open Wedge
variable {a : U} {T : Finset U}

omit [Fintype U] in
theorem row_copy_used (p : a ∈ T) (e : D.c (R.tip a) = 0) :
    ¬ R.success (D.B (R.tip a)) T := by
  let i : Ports T := (⟨a,p⟩,false)
  have y : R.port T i = R.tip a := rfl
  have d : D.B.submatrix (R.port T) (R.port T) *ᵥ axis F i =
      (-1:F) • (D.B (R.tip a) ∘ R.port T) := by
    ext j
    change D.B.submatrix (R.port T) (R.port T) j ⬝ᵥ axis F i = _
    rw [dot_axis,submatrix_apply,y,D.form.entry,Pi.smul_apply,smul_eq_mul,
      neg_one_mul,Function.comp_apply]
  intro h
  have w := h (cons (-1) (cons 0 (axis F i))) (kernel_eq.mpr (by
    simp only [dot_axis,Function.comp_apply,y,D.form.diagonal,e,d,true_and,mul_zero,
      zero_smul,zero_add]))
  exact neg_ne_zero.mpr one_ne_zero (cons_eq_zero.mp w).1

structure Temporary (R : Hubs D H) (a : U) : Prop where
  only : ∀ b, R.tag b = R.tag a → b = a
  silent : ∀ l, D.B (R.hub (R.tag a)) l = 0
  off : D.c (R.tip a) = 0

namespace Temporary
variable (m : R.Temporary a)
include m

omit [Fintype U] in
theorem avoids (e : a ∉ T) (i : Ports T) :
    R.port T i ≠ R.hub (R.tag a) := by
  intro q
  have p : R.tag i.1 = R.tag a := by rw [← R.port_tag T i,q,R.own]
  exact e (m.only _ p ▸ i.1.property)

omit [Fintype U] in
theorem without (e : a ∉ T) : ¬ R.success (axis F (R.hub (R.tag a))) T := by
  intro h
  exact h.nonzero_right (funext fun j => Pi.single_eq_of_ne (m.avoids e j) _)

omit [Fintype U] in
theorem axes {l : List U} (e : a ∉ l) :
    OnAxes {i | i ≠ R.hub (R.tag a)} (bundle R l) := by
  induction l with
  | nil => exact .unit
  | cons i l ih =>
    have u : R.tag i ≠ R.tag a := fun q => e (List.mem_cons.mpr (Or.inl (m.only i q).symm))
    rw [bundle,bothEnds,mul_assoc]
    refine .left ?_ (.left ?_ (ih fun q => e (List.mem_cons.mpr (Or.inr q))))
    · intro h
      exact u (by rw [tag,h,R.own])
    · intro h
      exact u (by rw [← R.own (R.tag i),h,R.own])

set_option maxHeartbeats 800000 in
omit [Fintype U] in
theorem forced [DecidableEq U] (e : a ∉ T) :
    R.success (D.B (R.tip a)) T ↔ R.success (axis F (R.hub (R.tag a))) (insert a T) := by
  have v : a ∉ T.toList := by simpa using e
  have y : tested (matrixForm D.form) D.c (axis F (R.hub (R.tag a)))
      (bundle R (a::T.toList)) ≠ 0 ↔
      R.success (axis F (R.hub (R.tag a))) (insert a T) :=
    bundle_test (T := insert a T) R D.c (axis F (R.hub (R.tag a))) (List.nodup_cons.mpr ⟨v,T.nodup_toList⟩) (fun i => by simp)
  rw [← y,← read_bundle,bundle,bothEnds,copy_identity D.form m.silent (R.diff a)
    m.off (m.axes v),neg_ne_zero]

end Temporary

end

/-! P.11.1 for every unit trial used by W.5. The sum on the
single-test side omits precisely the requested temporary pair.
Both signs of the remaining exchange costs are allowed. -/
section
variable {a : U} {T : Finset U} {f : I → Prop}

omit [Fintype U] in
theorem gate_used (h : AllGates D f) (b : f i) (m : ∃ j, R.port T j = i) :
    R.success (axis F i) T ↔ TwoGates R f T := by
  refine ⟨fun e => (h.gate_iff T).mp ⟨i,(h.onGate _ b).trans_ne one_ne_zero,e⟩,?_⟩
  rintro ⟨d,j,k,n,u⟩
  obtain ⟨l,q⟩ := m
  apply ((h.select (R := R) T b).criterion (D.form.pull _)).mpr
  rcases (u l).mp (by rwa [q]) with rfl|rfl
  · subst i
    exact ⟨d,l,k,by simp [axis],by simp [axis,n.symm],u⟩
  · subst i
    exact ⟨d,l,j,by simp [axis],by simp [axis,n],fun r => by simpa [or_comm] using u r⟩

namespace Temporary
variable (m : R.Temporary a) (h : AllGates D f) (b : f (R.hub (R.tag a)))
include m h b

omit [Fintype U] in
theorem selected : R.success (axis F (R.hub (R.tag a))) T ↔ a ∈ T ∧ TwoGates R f T := by
  by_cases e : a ∈ T
  · rw [and_iff_right e]
    exact gate_used h b ⟨(⟨a,e⟩,true),rfl⟩
  · exact iff_of_false (m.without e) (fun v => e v.1)

omit [Fintype U] in
theorem read_cost [DecidableEq U] (w : U → ℤ) (r : ℤ) :
    (∃ T, R.success (D.B (R.tip a)) T ∧ ∑ i ∈ T, w i = r) ↔
      ∃ T, a ∈ T ∧ TwoGates R f T ∧ ∑ i ∈ T, w i = r + w a := by
  constructor
  · rintro ⟨T,q,v⟩
    have e : a ∉ T := fun y => row_copy_used y m.off q
    exact ⟨insert a T,mem_insert_self _ _,
      ((m.selected h b).mp ((m.forced e).mp q)).2,by rw [sum_insert e,v,add_comm]⟩
  · rintro ⟨T,q,y,v⟩
    refine ⟨T.erase a,(m.forced (notMem_erase _ _)).mpr ?_,?_⟩
    · rw [insert_erase q]; exact (m.selected h b).mpr ⟨q,y⟩
    · have l := sum_erase_add _ w q
      rw [v] at l
      exact add_right_cancel l

end Temporary

end

end NR53.Skew.Hubs
