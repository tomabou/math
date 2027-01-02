import NR15.DP.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

theorem Line.enlarge (v : Line R D θ a t) (e : D ⊆ E) : Line R E θ a t :=
  fun i h k => v i h (fun r => k (e r))

theorem Line.comp (v : Line R D θ a t) (w : Line R D φ θ s) :
    Line R D φ a (t*s) := by
  intro i hi ni
  rw [v _ hi ni,w _ hi ni,mul_assoc]

theorem Line.inv (v : Line R D θ a t) (nt : t ≠ 0) : Line R D a θ t⁻¹ := by
  intro i hi ni
  rw [v _ hi ni,inv_mul_cancel_left₀ nt]

theorem Line.refl (R D : Finset ℕ) (a : Col F) : Line R D a a 1 :=
  fun _i _ _ => (one_mul _).symm

theorem Line.eq (h : ∀ i ∈ R, i ∉ D → a i = 0) : Line R D θ a 0 := by
  intro i hi ne
  rw [h i hi ne,zero_mul]

theorem Line.unsub (u : Line R D θ (a - t • b) s) {v : F} (w : Line R D θ b v) :
    Line R D θ a (s+t*v) := by
  intro i hi ne
  have e := u i hi ne
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,w i hi ne] at e
  rw [sub_eq_iff_eq_add.mp e,add_mul,mul_assoc]

structure Cut (V R : Finset ℕ) (A : Columns F) where
  part : Finset ℕ
  out : Col F
  weight : Col F
  sub : part ⊆ V
  rows : part ⊆ R
  rank : Bound R part A out weight

namespace Cut
variable {C B : Cut V R A}

def Tag (C : Cut V R A) (a : Col F) : Prop := ∃ t, Line R C.part C.out a t
def Below (C B : Cut V R A) : Prop := C.part ⊆ B.part ∧ B.Tag C.out

theorem output (C : Cut V R A) : C.Tag C.out := ⟨1,.refl _ _ _⟩

theorem member (C : Cut V R A) (hi : i ∈ C.part) : C.Tag (A i) :=
  ⟨C.weight i,C.rank i hi⟩

theorem Tag.vanish (h : ∀ i ∈ R, i ∉ C.part → a i = 0) : C.Tag a :=
  ⟨0,Line.eq h⟩

theorem Tag.up (v : C.Tag a) (l : C.Below B) : B.Tag a := by
  obtain ⟨t,u⟩ := v
  obtain ⟨s,w⟩ := l.2
  exact ⟨t*s,(u.enlarge l.1).comp w⟩

theorem Below.trans {Z : Cut V R A} (h : C.Below B) (k : B.Below Z) : C.Below Z :=
  ⟨h.1.trans k.1,h.2.up k⟩

theorem Tag.change (u : C.Tag a) (e : ∀ i ∈ R, i ∉ C.part → b i = a i) : C.Tag b := by
  obtain ⟨s,v⟩ := u
  exact ⟨s,fun i hi ni => (e i hi ni).trans (v i hi ni)⟩

theorem Tag.unsub (u : C.Tag (a - t • b)) (v : C.Tag b) : C.Tag a := by
  obtain ⟨s,w⟩ := u
  obtain ⟨r,k⟩ := v
  exact ⟨_,w.unsub k⟩

theorem Tag.no_pair (u : C.Tag a) (v : C.Tag b) (pr : P ⊆ R) :
    ¬ Pair V A a b P := by
  intro z
  obtain ⟨_,w⟩ := u
  obtain ⟨s,k⟩ := v
  obtain ⟨x,_,hθ,hb⟩ := (z.outer pr C.sub C.rank w).interpolate 0 0 1
  rw [k.form pr,hθ,mul_zero] at hb
  exact zero_ne_one hb

theorem Tag.mend (u : C.Tag a) (g : Triangle R V A)
    (live : Alive R V A) (h : Best R (Pair V A a b) P)
    (w : C.Tag c) (wc : Present R c)
    (e : ∀ i ∈ R, i ∉ C.part → d i = b i)
    (ch : Chain C.part A c Q) :
    Best R (Pair V A c d) (P \ C.part ∪ Q) := by
  obtain ⟨r,k⟩ := u
  obtain ⟨s,j⟩ := w
  have o : Best (R \ C.part) (Pair V A C.out b) (P \ C.part) := by
    have sub := sdiff_subset_sdiff h.sub (Subset.refl C.part)
    refine ⟨sub,h.ok.outer h.sub C.sub C.rank k,?_⟩
    intro X hx hx'
    have inP := h.ok.inside h.sub C.sub C.rank k
    have un : X ∪ (P ∩ C.part) ⊆ R := union_subset (hx.trans sdiff_subset)
      (inter_subset_left.trans h.sub)
    have ex : (X ∪ (P ∩ C.part)) \ C.part = X := by
      ext i
      simp only [mem_sdiff,mem_union,mem_inter]
      exact ⟨fun t => t.1.resolve_right (fun r => t.2 r.2),
        fun t => ⟨Or.inl t,(mem_sdiff.mp (hx t)).2⟩⟩
    have ey : (X ∪ (P ∩ C.part)) ∩ C.part = P ∩ C.part := by
      ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun t => t.1.resolve_left (fun r => (mem_sdiff.mp (hx r)).2 t.2),
        fun t => ⟨Or.inr t,t.2⟩⟩
    have cmp := h.top _ un ((pair_split un C.sub C.rank k).mpr (by
      rw [ex,ey]; exact ⟨hx',inP⟩))
    intro i hi ni
    obtain ⟨p,hp,np,l⟩ := cmp i (mem_union_left _ hi)
      (fun r => ni (mem_sdiff.mpr ⟨r,(mem_sdiff.mp (hx hi)).2⟩))
    exact ⟨p,mem_sdiff.mpr ⟨hp,fun r => np (mem_union_right _ (mem_inter.mpr ⟨hp,r⟩))⟩,
      fun r => np (mem_union_left _ r),l⟩
  apply restore C.sub C.rows C.rank j _ (ch.best g C.rows C.sub live C.rank j wc)
  apply o.transfer
  intro X sub
  have eq (x : Col F) : read X x d = read X x b :=
    read_congr (fun _ _ => rfl) (fun i hi => e i (mem_sdiff.mp (sub hi)).1 (mem_sdiff.mp (sub hi)).2)
  exact ⟨fun q => ⟨q.two,fun x h₁ h₂ h₃ => q.inject x h₁ h₂ ((eq x).symm.trans h₃)⟩,
    fun q => ⟨q.two,fun x h₁ h₂ h₃ => q.inject x h₁ h₂ ((eq x).trans h₃)⟩⟩

end Cut

end NR15.DP
