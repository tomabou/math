import NR53.OpenForm

/-! Equality of the scalar tests with any word of as yet unused
coordinates. The unconditioned raw costs are recorded as well. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B C : Form F (I → F)} {P Q T : FamilyOut F I}
  {Z : Set I} {w : ℤ} {x : Ext F (I → F)}

def paidWord (P : FamilyOut F I) (A : Form F (I → F)) (l : List I) (w : ℤ) :=
  ∃ x, Raw P w x ∧ vac (A.C (word F (axis F) l * x)) ≠ 0

structure Mirror (Z : Set I) (P Q : FamilyOut F I) (A B : Form F (I → F)) : Prop where
  cost : ∀ w, (∃ x, Raw P w x) ↔ ∃ y, Raw Q w y
  scalar : ∀ l, (∀ i ∈ l, i ∈ Z) → ∀ w, paidWord P A l w ↔ paidWord Q B l w

omit [Fintype I] in
theorem Mirror.symm (h : Mirror Z P Q A B) : Mirror Z Q P B A :=
  ⟨fun w => (h.cost w).symm,fun l e w => (h.scalar l e w).symm⟩

omit [Fintype I] in
theorem Mirror.trans (h : Mirror Z P Q A B) (k : Mirror Z Q T B C) : Mirror Z P T A C :=
  ⟨fun w => (h.cost w).trans (k.cost w),fun l e w => (h.scalar l e w).trans (k.scalar l e w)⟩

namespace SplitForm
variable (q : SplitForm a A B)

def Silent (Z : Set I) :=
  ∀ i ∈ Z, q.lift (axis F i) = axis F i ∧ ∀ j, q.localForm.val (axis F i) (axis F j) = 0

omit [Fintype I] in
theorem scalar (h : OnAxes Set.univ x) : vac (B.C (q.send x)) = vac (A.C x) := by
  have e : (q.localForm.plus (B.pull q.lift)).C x = A.C x :=
    h.form_eq (fun i _ j _ => q.total i j)
  rw [send,Form.natural,← Form.combine,e,vac_push]

omit [Fintype I] in
theorem transport (m : q.Silent Z) (h : OnAxes Set.univ x) (l : List I)
    (e : ∀ i ∈ l, i ∈ Z) :
    OnAxes Set.univ (word F (axis F) l * x) ∧
    q.send (word F (axis F) l * x) = word F (axis F) l * q.send x := by
  induction l with
  | nil => rw [word,one_mul,one_mul]; exact ⟨h,rfl⟩
  | cons i l ih =>
    obtain ⟨u,v⟩ := ih (fun j t => e j (by simp [t]))
    obtain ⟨r,d⟩ := m _ (e i (by simp))
    have z : Wedge.cut (q.localForm.val (axis F i)) (q.localForm.C (word F (axis F) l * x)) = 0 := by
      rw [(u.contract _).cut_eq (g := 0),map_zero,LinearMap.zero_apply]
      exact fun j _ => d j
    rw [word,mul_assoc,mul_assoc]
    refine ⟨.left (Set.mem_univ i) u,?_⟩
    unfold send at v ⊢
    rw [Form.expand,z,add_zero,map_mul,push_gen,r,v]

omit [Fintype I] in
theorem mirror (m : q.Silent Z) (r : ∀ w x, Raw P w x → OnAxes Set.univ x)
    (d : Related P Q q.send) : Mirror Z P Q A B := by
  constructor
  · intro w
    constructor
    · rintro ⟨x,b⟩
      exact ⟨_,(d w _).mpr ⟨x,b,rfl⟩⟩
    · rintro ⟨y,b⟩
      obtain ⟨x,e,_⟩ := (d w _).mp b
      exact ⟨x,e⟩
  · intro l e w
    constructor
    · rintro ⟨x,b,y⟩
      obtain ⟨u,v⟩ := q.transport m (r _ _ b) l e
      exact ⟨_,(d w _).mpr ⟨x,b,rfl⟩,by rwa [← v,q.scalar u]⟩
    · rintro ⟨y,b,j⟩
      obtain ⟨x,c,rfl⟩ := (d w _).mp b
      obtain ⟨u,v⟩ := q.transport m (r _ _ c) l e
      exact ⟨_,c,by rwa [← q.scalar u,v]⟩

end SplitForm
end NR53.Wedge
