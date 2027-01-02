import NR15.DP.Interior

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

namespace Cut
variable {C : Cut V R A} {k : ℕ}

def offset (C : Cut V R A) (P : Finset ℕ) (i : ℕ) (x : Col F) :=
  C.out i - read (P \ C.part) x C.out

theorem residual (w : Line R C.part C.out c t)
    (pr : P ⊆ R) (hr : i ∈ R) (ni : i ∉ C.part) (x : Col F) :
    form (P ∩ C.part) c t (C.offset P i x) (-x) = act P i x c := by
  have h : read (P ∩ C.part) (-x) c = -read (P ∩ C.part) x c := by
    simp [read,neg_mul]
  rw [form,h,act,w.split pr,w _ hr ni,offset]
  ring

theorem transit_zero (pr : P ⊆ R) (hr : i ∈ R) (ni : i ∉ C.part)
    (u : Project V A a b P i x) :
    ∀ j ∈ P ∩ C.part, form (P ∩ C.part) (A j) (C.weight j) (C.offset P i x) (-x) = 0 := by
  intro j hj
  rw [residual (C.rank _ (mem_inter.mp hj).2) pr hr ni,act,u.transit j (mem_inter.mpr
    ⟨(mem_inter.mp hj).1,C.sub (mem_inter.mp hj).2⟩),sub_self]

theorem residual_regular (h : Pair V A a b P) (pr : P ⊆ R)
    (w : Line R C.part C.out c t) (hr : i ∈ R) (ni : i ∉ C.part)
    (u : Project V A a b P i x) (v : act P i x c ≠ 0) :
    Inside A C.weight c t (P ∩ C.part) := by
  apply inside_surj
  intro g l
  obtain ⟨y,hy,_,_⟩ := h.interpolate g 0 0
  let z := read (P \ C.part) y C.out
  let r := (l - form (P ∩ C.part) c t z y) / act P i x c
  refine ⟨z + r * C.offset P i x,y + r • (-x),?_,?_⟩
  · intro j hj
    rw [form_add,form_scale,transit_zero pr hr ni u j hj,mul_zero,add_zero]
    exact ((C.rank _ (mem_inter.mp hj).2).split pr y).symm.trans
      (hy j (mem_inter.mpr ⟨(mem_inter.mp hj).1,C.sub (mem_inter.mp hj).2⟩))
  · rw [form_add,form_scale,residual w pr hr ni,show r * _ = _ from div_mul_cancel₀ _ v,
      add_sub_cancel]

theorem proportion (h : Pair V A a b P) (pr : P ⊆ R)
    (w : Line R C.part C.out c t) (hr : i ∈ R) (ni : i ∉ C.part)
    (u : Project V A a b P i x) (v : act P i x c ≠ 0)
    (z : Line R C.part C.out d s) (kr : k ∈ R) (nk : k ∉ C.part)
    (y' : Project V A a b P k y) :
    act P k y d = (act P i x d / act P i x c) * act P k y c := by
  have p := residual_regular h pr w hr ni u v
  have ne := (residual w pr hr ni x).trans_ne v
  have e := p.separate (transit_zero pr kr nk y') (transit_zero pr hr ni u) ne d s
  rw [residual w pr kr nk,residual w pr hr ni,residual z pr kr nk,residual z pr hr ni] at e
  rw [e]
  ring

theorem after (h : Pair V A a b P) (pr : P ⊆ R) (C : Cut V R A)
    (sub : S ⊆ R) (Y : Columns F) (u : ∀ i ∈ S, Project V A a b P i (Y i)) :
    let rot := fun (d : Col F) i => act P i (Y i) d
    ∃ B : Cut (V ∩ S) S (rot ∘ A), B.part = C.part ∩ S ∧
      ∀ c, C.Tag c → B.Tag (rot c) := by
  intro rot
  have m : C.part ∩ S ⊆ V ∩ S := inter_subset_inter C.sub (Subset.refl _)
  by_cases v : ∃ (c : Col F), C.Tag c ∧ ∃ i ∈ S, i ∉ C.part ∧ rot c i ≠ 0
  · obtain ⟨c,⟨t,w⟩,i,hS,ni,ne⟩ := v
    let f := fun d => rot d i / rot c i
    have eq (d) (tag : C.Tag d) : Line S (C.part ∩ S) (rot c) (rot d) (f d) := by
      obtain ⟨s,z⟩ := tag
      intro k hk nk
      exact proportion h pr w (sub hS) ni (u i hS) ne z (sub hk)
        (fun p => nk (mem_inter.mpr ⟨p,hk⟩)) (u _ hk)
    exact ⟨⟨_,rot c,f ∘ A,m,inter_subset_right,
      fun j hj => eq _ (C.member (mem_inter.mp hj).1)⟩,rfl,fun d hd => ⟨_,eq d hd⟩⟩
  have eq (d) (hd : C.Tag d) : Line S (C.part ∩ S) 0 (rot d) 0 :=
    Line.eq fun i hi ni => by_contra fun ne => v ⟨d,hd,i,hi,
      fun k => ni (mem_inter.mpr ⟨k,hi⟩),ne⟩
  exact ⟨⟨_,0,0,m,inter_subset_right,fun j hj => eq _ (C.member (mem_inter.mp hj).1)⟩,
    rfl,fun d hd => ⟨_,eq d hd⟩⟩

end Cut

end NR15.DP
