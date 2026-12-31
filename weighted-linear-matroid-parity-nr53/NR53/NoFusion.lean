import NR53.GateBlock
import NR53.Guide

/-! W.5. A temporary pair has an isolated auxiliary pivot. A local
test whose source is supported only there must include the real mate.
Consequently the physical row of that mate kills every such response. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {S : Finset U} {r z : I → F}

section

structure SingleGate (R : Hubs D H) (k : H) (i : I) : Prop where
  input : D.c (R.hub k) ≠ 0
  null : ∀ j, D.B (R.hub k) j = 0
  only : ∀ j, R.tag j = k → R.tip j = i

namespace SingleGate
variable (a : SingleGate R k i)
include a

omit [Fintype U] in
theorem mate : R.ofAxis i = k ∧ i ≠ R.hub k := by
  obtain ⟨j,p⟩ := R.exists_tip k
  rw [← a.only _ p]
  exact ⟨p,by rw [← p]; exact R.diff _⟩

theorem full (E : R.Resolution) : E.full k := by
  by_contra e
  exact a.input (E.pivot_input e)

omit [Fintype U] in
theorem coupled {T : Finset U} (b : ∀ j, j ≠ R.hub k → r j = 0)
    (h : (R.inputRow r).success z T) :
    ∃ u : Ports T, R.port T u = R.hub k ∧ ∃ v, R.port T v = i := by
  have t := h.flip
  rw [neg_zero] at t
  have c : r ∘ R.port T ≠ 0 := t.nonzero_right
  obtain ⟨u,y⟩ := dot_separates c
  have m : R.port T u = R.hub k := by by_contra e; exact y (b _ e)
  have p : R.tag u.1 = k := by rw [← R.port_tag T u,m,R.own]
  exact ⟨u,m,(u.1,false),a.only _ p⟩

omit [Fintype U] in
theorem first_law (S : Finset U) (b : ∀ j, j ≠ R.hub k → r j = 0) :
    R.Blocks S r (D.B i) := by
  intro T _ h
  obtain ⟨u,m,v,p⟩ := a.coupled b h
  let B := D.B.submatrix (R.port T) (R.port T)
  have e : B *ᵥ axis F u = 0 := by
    ext j
    change B j ⬝ᵥ axis F u = 0
    rw [dot_axis,show B j u = D.B (R.port T j) (R.port T u) from rfl,
      m,D.form.entry,a.null,neg_zero]
  have n : ¬Regular B := by
    intro d
    have q := congrFun (d _ e) u
    simp [axis] at q
  obtain ⟨t,x,y,l⟩ := (test_iff (D.form.pull (R.port T))).mp h
  have w := singular_head (D.form.pull _) n y
  have q := y.kill
  rw [Skew.action,cons_eq_zero,w,zero_smul,sub_zero] at q
  apply l
  rw [zero_mul,zero_add]
  change (D.B i ∘ R.port T) ⬝ᵥ x = 0
  rw [← p]
  exact congrFun q.2 v

omit [Fintype U] in
theorem second_law (b : ∀ j, j ≠ R.hub k → r j = 0)
    (q : ∀ j ∈ S, ∀ t, R.ofAxis t = R.tag j → D.B i t = 0) (e : z i = 0) :
    R.Blocks S r z := by
  intro T d h
  obtain ⟨u,m,v,p⟩ := a.coupled b h
  have y : D.B.submatrix (R.port T) (R.port T) *ᵥ axis F v = 0 := by
    ext j
    change D.B.submatrix (R.port T) (R.port T) j ⬝ᵥ axis F v = 0
    rw [dot_axis,submatrix_apply,p,D.form.entry,q _ (d j.1.property) _ (R.port_tag T j),neg_zero]
  have c : (r ∘ R.port T) v = 0 := by
    rw [Function.comp_apply,p,b _ a.mate.2]
  have t : (z ∘ R.port T) v = 0 := by rw [Function.comp_apply,p,e]
  have w := h (cons 0 (cons 0 (axis F v))) (kernel_eq.mpr (by
    change 0*0 + (z ∘ R.port T) ⬝ᵥ axis F v = 0 ∧
      (r ∘ R.port T) ⬝ᵥ axis F v = 0*0 ∧ _ = _
    simp only [dot_axis,c,t,zero_mul,zero_add,zero_smul,true_and]
    exact y))
  have n := congrFun (cons_eq_zero.mp (cons_eq_zero.mp w).2).2 v
  simp [axis] at n

end SingleGate

end

/-! W.5. Before the endpoint, if no two-gate support is tight,
the true decomposition cannot merge even one temporary pair into
another component. This uses only the local realization theorem. -/
namespace SingleGate
variable (a : SingleGate R k i) (E : R.Resolution)
  (b : R.Blocks univ D.c (axis F (R.hub k)))

include a b

theorem normal (j : I) (e : j ≠ R.hub k) : E.row k j = 0 := by
  by_contra m
  have v : E.together k (R.ofAxis (R.hub k)) := by rw [R.own]; exact E.eqv.refl k
  have h := E.in_space (a.full E) (E.diff_on v (E.atom m)) (E.diff_orth ..)
  have q := (R.blocks_iff ..).mp b _ h
  rw [Resolution.diff,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis] at q
  simp [axis,e,m] at q

def localParts (E : R.Resolution) (k : H) :=
  univ.filter fun j => E.together k (R.tag j)

theorem internal (p : E.together k (R.ofAxis j)) (e : j ≠ R.hub k) :
    axis F j ∈ R.W (localParts E k) (E.row k) := by
  apply (E.inside (a.full E) _).mpr
  refine ⟨?_,by rw [dot_axis,a.normal E b j e]⟩
  intro t n
  exact Pi.single_eq_of_ne (fun y : t = j => n (by rw [y]; exact p)) _

theorem vanishes (p : E.together k (R.ofAxis j)) : D.B i j = 0 := by
  by_cases e : j = R.hub k
  · rw [e,D.form.entry,a.null,neg_zero]
  have r := a.first_law (localParts E k) (a.normal E b)
  have m := (R.blocks_iff ..).mp r _ (a.internal E b p e)
  rwa [dot_axis] at m

theorem alone (p : E.together k l) : k = l := by
  by_contra e
  have v : E.together k (R.ofAxis (R.hub l)) := by rwa [R.own]
  have m := a.internal E b v (fun q => e (by
    rw [← R.own k,← R.own l,q]))
  have u : R.hub l ≠ i := fun q => e (by
    have z := congrArg R.ofAxis q
    rwa [R.own,a.mate.1,eq_comm] at z)
  have z : R.Blocks (localParts E k) (E.row k) (axis F (R.hub l)) := by
    refine a.second_law (a.normal E b) ?_ (Pi.single_eq_of_ne (Ne.symm u) _)
    intro j d t q
    apply a.vanishes E b
    rw [q]
    exact (mem_filter.mp d).2
  have y := (R.blocks_iff ..).mp z _ m
  simp [axis] at y

theorem keeps (g : Guide E) :
    g.pin k = R.hub k ∧ g.vec i = axis F i ∧ g.vec (R.hub k) = axis F (R.hub k) ∧
    g.velocity i = -1 ∧ g.velocity (R.hub k) = 1 := by
  have m := a.full E
  have e : g.pin k = R.hub k := by
    by_contra n
    exact g.atPin m (a.normal E b _ n)
  have y : ¬E.dark k := fun n => E.inactive n m
  simp [e,Guide.point,Guide.vec,Guide.coeff,Guide.velocity,Guide.active,
    a.mate.1,a.mate.2,R.own,m,y,a.normal E b i a.mate.2]

end SingleGate

end NR53.Skew.Hubs
