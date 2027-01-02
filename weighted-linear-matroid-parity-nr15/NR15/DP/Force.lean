import NR15.DP.Class

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {C B : Cut V R A}

theorem Cut.Tag.sub (h : C.Tag a) (k : C.Tag b) (t : F) : C.Tag (a - t • b) := by
  obtain ⟨s,r⟩ := h
  obtain ⟨u,v⟩ := k
  refine ⟨s-t*u,fun i hi n => ?_⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r i hi n,v i hi n,sub_mul,mul_assoc]

theorem Cut.Tag.determinant (h : C.Tag a) (k : C.Tag b)
    (hi : i ∈ R) (ni : i ∉ C.part) (hj : j ∈ R) (nj : j ∉ C.part) :
    a i * b j = b i * a j := by
  obtain ⟨s,r⟩ := h
  obtain ⟨u,v⟩ := k
  rw [r _ hi ni,r _ hj nj,v _ hi ni,v _ hj nj]
  ring

/-- A visible coefficient outside a class precedes every internal row. -/
theorem Cut.Tag.lt (h : C.Tag a) (g : Open R V A)
    (hi : i ∈ R) (ni : i ∉ C.part) (v : a i ≠ 0) (hj : j ∈ C.part) :
    i < j := by
  have u : C.part.Nonempty := ⟨_,hj⟩
  let m := C.part.min' u
  have z : m ∈ C.part := min'_mem ..
  obtain ⟨k,hk,w⟩ := g.live _ (C.sub z)
  have nk : k ∉ C.part := fun r => w (g.dag _ (C.sub z) _ hk (min'_le _ _ r))
  have y : A m i ≠ 0 := fun t => mul_ne_zero v w (by
    rw [h.determinant (C.member z) hi ni hk nk,t,zero_mul])
  exact lt_of_lt_of_le (lt_of_not_ge fun e => y (g.dag _ (C.sub z) _ hi e))
    (min'_le _ _ hj)

theorem Cut.Tag.force (h : C.Tag a) (k : C.Tag d) (g : Open R V A)
    (hi : i ∈ R) (v : a i ≠ 0) (z : d i = 0)
    (hd : Present R d) (l : ∀ j ∈ R, i < j → d j = 0) : i ∈ C.part := by
  by_contra ni
  obtain ⟨j,hj,w⟩ := hd
  have nj : j ∉ C.part := fun r => w (l _ hj (h.lt g hi ni v r))
  exact mul_ne_zero v w (by rw [h.determinant k hi ni hj nj,z,zero_mul])

theorem Miss.force (h : Miss R V A a b) (g : Open R V A)
    (hi : i ∈ R) (v : a i ≠ 0) (z : (b-t • a) i = 0)
    (hd : Present R (b-t • a)) (l : ∀ j ∈ R, i < j → (b-t • a) j = 0) :
    i ∈ fiber R V A a ∧ Miss R V A (A i) (b-t • a) := by
  obtain ⟨C,p,q⟩ := h
  have k := q.sub p t
  have r := p.force k g hi v z hd l
  exact ⟨mem_fiber.mpr ⟨C.sub r,C,p,C.member r⟩,C,C.member r,k⟩

/-- Complete children of the split produce the exact failure certificate.
Thus their edges can be replayed even if a lower-level shortcut was used. -/
theorem Miss.split (g : Open R V A) (hi : i ∈ R) (hv : i ∈ V)
    (v : a i ≠ 0) (z : (b-t • a) i = 0)
    (hd : Present R (b-t • a)) (l : ∀ j ∈ R, i < j → (b-t • a) j = 0) :
    Miss R V A a b ↔ Miss R V A (A i) (b-t • a) ∧ Miss R V A (A i) a := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := h.force g hi v z hd l
    exact ⟨k,(mem_fiber.mp w).2.swap⟩
  rintro ⟨x,y⟩
  have u := g.live _ hv
  exact ⟨_,(g.full_tag u).mpr y, ((g.full_tag u).mpr x).unsub ((g.full_tag u).mpr y)⟩

/-- The second child must discard the internal part of the first class.
Only changes on its rows are allowed. -/
def SameOutside (R V : Finset ℕ) (A : Columns F) (a b c : Col F) :=
  ∀ i ∈ R, i ∉ fiber R V A a → b i = c i

theorem SameOutside.miss (g : Open R V A) (v : Present R a)
    (h : SameOutside R V A a b c) : Miss R V A a b ↔ Miss R V A a c := by
  rw [← g.full_tag v, ← g.full_tag v]
  exact ⟨fun r => r.change fun i hi ni => (h i hi (by rwa [← g.part v])).symm,
    fun r => r.change fun i hi ni => h i hi (by rwa [← g.part v])⟩


end NR15.DP
