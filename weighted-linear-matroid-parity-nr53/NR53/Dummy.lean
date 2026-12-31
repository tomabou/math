import NR53.PortSpec

/-! Two isolated auxiliary coordinates can be paired with the
two test rows. What remains must be regular without either one. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I J U H : Type} [Field F] [Fintype I] {A : Matrix I I F}
  {c z : I → F} {g : I → Prop} {i j : I}

def AwayKernel (A : Matrix I I F) (g : I → Prop) :=
  ∀ x, A *ᵥ x = 0 → (∀ i, g i → x i = 0) → x = 0

def IsolatedRows (A : Matrix I I F) (g : I → Prop) :=
  ∀ i, g i → ∀ j, A i j = 0

abbrev Rest (g : I → Prop) := {i : I // ¬ g i}

theorem IsolatedRows.null (p : IsolatedRows A g) (e : g i) (x : I → F) :
    (A *ᵥ x) i = 0 :=
  sum_eq_zero fun j _ => by change A i j * x j = 0; rw [p _ e j,zero_mul]

theorem IsolatedRows.col [DecidableEq I] (p : IsolatedRows A g)
    (a : Alt A) (e : g i) : A *ᵥ axis F i = 0 := by
  ext j
  change A j ⬝ᵥ axis F i = 0
  rw [dot_axis,a.entry,p _ e j,neg_zero]

theorem away_iff [Fintype (Rest g)] (p : IsolatedRows A g) :
    AwayKernel A g ↔ Regular (A.submatrix (Subtype.val : Rest g → I) Subtype.val) := by
  classical
  have y (x : Rest g → F) (i : Rest g) :
      (A *ᵥ embed Subtype.val x) i.val =
        (A.submatrix (Subtype.val : Rest g → I) Subtype.val *ᵥ x) i :=
    dot_embed Subtype.val (A i.val) x
  constructor
  · intro u x q
    have h : A *ᵥ embed Subtype.val x = 0 := by
      ext i
      by_cases v : g i
      · exact p.null v _
      · exact (y x ⟨i,v⟩).trans (congrFun q _)
    have t := u _ h (fun i e => embed_out (fun l b => l.2 (b ▸ e)) x)
    ext i
    exact (embed_at Subtype.val_injective x i).symm.trans (congrFun t _)
  · intro u x q z
    let m : Rest g → F := x ∘ Subtype.val
    have e : embed Subtype.val m = x := by
      refine embed_back Subtype.val_injective _ ?_
      intro i h
      by_cases d : g i
      · exact z i d
      · exact (h ⟨i,d⟩ rfl).elim
    have v : m = 0 := u m (by
      ext i
      rw [← y,e,q]; rfl)
    ext i
    by_cases d : g i
    · exact z _ d
    · exact congrFun v ⟨i,d⟩

theorem Test.nonzero_right (h : Test A c z 0) : z ≠ 0 := by
  rintro rfl
  have e := h (cons 1 (cons 0 0)) (kernel_eq.mpr (by simp))
  exact one_ne_zero (cons_eq_zero.mp e).1

theorem Test.different (h : Test A c z 0) : c ≠ z := by
  rintro rfl; exact no_double _ h

/-! One source touches all the auxiliary axes. One readout can
specify any subcollection. Success forces exactly one marked and
one unmarked auxiliary axis, and a regular physical block. -/
section

structure Gates (A : Matrix I I F) (c z : I → F) (g : I → Prop) : Prop where
  silent : IsolatedRows A g
  onGate : ∀ i, g i → c i = 1 ∧ (z i = 0 ∨ z i = 1)
  offGate : ∀ i, ¬g i → c i = 0 ∧ z i = 0

namespace Gates
variable (u : Gates A c z g)
include u

theorem distinct (h : Test A c z 0) (a : Alt A) (b : g i) (d : g j)
    (e : z i = z j) : i = j := by
  classical
  let v := axis F i - axis F j
  have p : A *ᵥ v = 0 := by rw [show v = _ - _ from rfl,mulVec_sub,
    u.silent.col a b,u.silent.col a d,sub_self]
  have m := h (cons 0 (cons 0 v)) (kernel_eq.mpr (by
    rw [p]; simp [v,dotProduct_sub,dot_axis,e,(u.onGate _ b).1,(u.onGate _ d).1]))
  have y := sub_eq_zero.mp (cons_eq_zero.mp (cons_eq_zero.mp m).2).2
  by_contra l
  have := congrFun y i
  simp [axis,l] at this

theorem outside (h : Test A c z 0) : AwayKernel A g := by
  intro x m v
  have e : c ⬝ᵥ x = 0 ∧ z ⬝ᵥ x = 0 := by
    constructor <;> apply sum_eq_zero <;> intro i _ <;> by_cases q : g i
    · rw [v i q,mul_zero]
    · rw [(u.offGate i q).1,zero_mul]
    · rw [v i q,mul_zero]
    · rw [(u.offGate i q).2,zero_mul]
  have b := h (cons 0 (cons 0 x)) (kernel_eq.mpr (by simp [e,m]))
  exact (cons_eq_zero.mp (cons_eq_zero.mp b).2).2

theorem force (h : Test A c z 0) (a : Alt A) :
    ∃ i j, z i = 1 ∧ z j = 0 ∧ ∀ k, g k ↔ k = i ∨ k = j := by
  obtain ⟨i,m⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp h.nonzero_right
  obtain ⟨j,v⟩ : ∃ j, c j ≠ z j := Function.ne_iff.mp h.different
  have b : g i := by by_contra p; exact m (u.offGate i p).2
  have d : g j := by
    by_contra p
    exact v ((u.offGate j p).1.trans (u.offGate j p).2.symm)
  have r := (u.onGate _ b).2.resolve_left m
  have y := (u.onGate _ d).2.resolve_right (fun q => v ((u.onGate _ d).1.trans q.symm))
  refine ⟨i,j,r,y,fun k => ⟨fun w => ?_,?_⟩⟩
  · rcases (u.onGate k w).2 with q|q
    · exact Or.inr (u.distinct h a w d (q.trans y.symm))
    · exact Or.inl (u.distinct h a w b (q.trans r.symm))
  · rintro (rfl|rfl) <;> assumption

theorem recover (b : AwayKernel A g) (m : z i = 1) (v : z j = 0)
    (e : ∀ k, g k ↔ k = i ∨ k = j) : Test A c z 0 := by
  classical
  have w := (e i).mpr (Or.inl rfl)
  have y := (e j).mpr (Or.inr rfl)
  have p : z = axis F i := by
    ext k
    by_cases d : g k
    · rcases (e k).mp d with rfl|rfl
      · simp [axis,m]
      · have q : k ≠ i := by rintro rfl; exact one_ne_zero (m.symm.trans v)
        simp [axis,v,q]
    · have q : k ≠ i := fun r => d (r.symm ▸ w)
      simp [axis,(u.offGate k d).2,q]
  have r : c - z = axis F j := by
    ext k
    by_cases d : g k
    · rw [Pi.sub_apply,(u.onGate k d).1]
      rcases (e k).mp d with rfl|rfl
      · have q : k ≠ j := by rintro rfl; exact one_ne_zero (m.symm.trans v)
        simp [axis,m,q]
      · simp [axis,v]
    · have q : k ≠ j := fun l => d (l.symm ▸ y)
      simp [axis,(u.offGate k d).1,(u.offGate k d).2,q]
  intro x t
  obtain ⟨a,X,rfl⟩ := split x
  obtain ⟨d,h,rfl⟩ := split X
  obtain ⟨q,f,l⟩ := kernel_eq.mp t
  have u₁ := congrFun l j
  rw [u.silent.null y,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,(u.onGate _ y).1,v,
    smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero] at u₁
  subst d
  have u₂ := congrFun l i
  rw [u.silent.null w,zero_smul,zero_add,Pi.smul_apply,m,smul_eq_mul,mul_one] at u₂
  subst a
  simp only [zero_mul,zero_add,zero_smul] at q f l
  have k₁ : h i = 0 := by rw [p,axis_dot] at q; exact q
  have k₂ : h j = 0 := by rw [← axis_dot h j,← r,sub_dotProduct,q,f,sub_zero]
  have o := b h l (by intro k d; rcases (e k).mp d with rfl|rfl <;> assumption)
  rw [o,cons_zero,cons_zero]

theorem criterion (a : Alt A) : Test A c z 0 ↔ AwayKernel A g ∧
    ∃ i j, z i = 1 ∧ z j = 0 ∧ ∀ k, g k ↔ k = i ∨ k = j := by
  exact ⟨fun q => ⟨u.outside q,u.force q a⟩,by
    rintro ⟨b,i,j,m,v,e⟩; exact u.recover b m v e⟩

end Gates

end

end NR53.Skew
