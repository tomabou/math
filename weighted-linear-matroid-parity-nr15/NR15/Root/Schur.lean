import NR53.Skew

/-! Elimination on a fixed universe. A passive matrix entry can only be
queried when both axes are live. Lifting a load on live axes is useful
for proving chain composition without imposing any enumeration on the
pivots. All alternating-matrix facts apply in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root
namespace Schur
open NR53 NR53.Skew Matrix Finset

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {Q R S T : Finset I} {x y z : I → F}

def On (Q : Finset I) (x : I → F) : Prop := ∀ i, i ∉ Q → x i = 0

theorem On.mono (a : On Q x) (sub : Q ⊆ R) : On R x :=
  fun i h => a i (fun t => h (sub t))

theorem On.add (a : On Q x) (b : On Q y) : On Q (x+y) := by
  intro i hi
  simp [a i hi,b i hi]

theorem On.sub (a : On Q x) (b : On Q y) : On Q (x-y) := by
  intro i hi
  simp [a i hi,b i hi]

theorem On.single {i : I} (hi : i ∈ Q) (c : F) : On Q (Pi.single i c) :=
  fun j hj => Pi.single_eq_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi)) _

def Nonsingular (A : Matrix I I F) (Q : Finset I) : Prop :=
  ∀ x, On Q x → (∀ i ∈ Q, (A *ᵥ x) i = 0) → x = 0

def block (A : Matrix I I F) (Q : Finset I) : Matrix ↥Q ↥Q F :=
  A.submatrix Subtype.val Subtype.val

def cut (Q : Finset I) (x : I → F) : ↥Q → F := fun i => x i.val

def extend (Q : Finset I) (u : ↥Q → F) (i : I) : F := if h : i ∈ Q then u ⟨i,h⟩ else 0

theorem extend_on (Q : Finset I) (u : ↥Q → F) : On Q (extend Q u) :=
  fun _ n => dite_eq_right n

@[simp] theorem cut_extend (Q : Finset I) (u : ↥Q → F) :
    cut Q (extend Q u) = u := by
  funext i
  simp [cut,extend,i.property]

theorem On.cut_eq_zero (a : On Q x) (z : cut Q x = 0) : x = 0 := by
  funext i
  by_cases t : i ∈ Q
  · exact congrFun z ⟨i,t⟩
  exact a i t

def cols (A : Matrix I I F) (Q : Finset I) : Matrix I ↥Q F :=
  A.submatrix id Subtype.val
def rows (A : Matrix I I F) (Q : Finset I) : Matrix ↥Q I F :=
  A.submatrix Subtype.val id

theorem On.mul (h : On Q x) (A : Matrix I I F) :
    A *ᵥ x = cols A Q *ᵥ cut Q x := by
  funext i
  change (∑ j, A i j * x j) = ∑ j : ↥Q, A i j.val * x j.val
  rw [← sum_subtype Q (fun _ => Iff.rfl) (fun j => A i j * x j)]
  exact (sum_subset (subset_univ Q) fun j _ n => by rw [h j n,mul_zero]).symm

theorem On.block_mul (h : On Q x) (A : Matrix I I F) :
    cut Q (A *ᵥ x) = block A Q *ᵥ cut Q x := by
  rw [h.mul A]
  rfl

theorem nonsingular_iff : Nonsingular A Q ↔ Regular (block A Q) := by
  constructor
  · intro h u hu
    have e := (extend_on Q u).block_mul A
    rw [cut_extend,hu] at e
    have z := h _ (extend_on Q u) (fun i hi => congrFun e ⟨i,hi⟩)
    rw [← cut_extend Q u,z]
    rfl
  intro h x a z
  refine a.cut_eq_zero (h _ ?_)
  rw [← a.block_mul A]
  exact funext fun i => z _ i.property

/-- Q has already been eliminated, S contains all axes retained for
subsequent tests. For input y the correction x has support in Q. -/
structure Eliminated (A : Matrix I I F) (Q : Finset I) (B : Matrix I I F)
    (S : Finset I) : Prop where
  away : Disjoint Q S
  regular : Nonsingular A Q
  lift : ∀ y, On S y → ∃ x, On Q x ∧
    (∀ i ∈ Q, (A *ᵥ (y+x)) i = 0) ∧
    (∀ i ∈ S, (A *ᵥ (y+x)) i = (B *ᵥ y) i)

theorem initial (A : Matrix I I F) (S : Finset I) :
    Eliminated A ∅ A S := by
  refine ⟨disjoint_empty_left _,fun x a _ => funext fun i => a i (notMem_empty _),?_⟩
  intro y _
  exact ⟨0,fun _ _ => rfl,by simp,by simp⟩

theorem Eliminated.restrict (a : Eliminated A Q B S) (sub : T ⊆ S) :
    Eliminated A Q B T := by
  refine ⟨a.away.mono_right sub,a.regular,?_⟩
  intro y h
  obtain ⟨x,u,v,w⟩ := a.lift _ (h.mono sub)
  exact ⟨x,u,v,fun _ t => w _ (sub t)⟩

theorem Eliminated.union_iff (a : Eliminated A Q B S) (sub : R ⊆ S) :
    Nonsingular A (Q ∪ R) ↔ Nonsingular B R := by
  have dis := disjoint_left.mp (a.away.mono_right sub)
  constructor
  · intro h y b z
    obtain ⟨x,u,v,w⟩ := a.lift _ (b.mono sub)
    have e := h (y+x) ((b.mono subset_union_right).add (u.mono subset_union_left))
      (by
        intro i hi
        rcases mem_union.mp hi with s|s
        · exact v i s
        rw [w i (sub s),z i s])
    funext i
    by_cases r : i ∈ R
    · have q := congrFun e i
      simpa only [Pi.add_apply,u i (fun t => dis t r),add_zero] using q
    exact b i r
  intro h y b z
  let l := fun i => if i ∈ R then y i else 0
  have t : On R l := fun _ n => ite_eq_right n
  obtain ⟨x,u,v,w⟩ := a.lift _ (t.mono sub)
  have m : On Q (y-(l+x)) := by
    intro i hi
    by_cases r : i ∈ R
    · simp [l,r,u i hi]
    simp [l,r,u i hi,b i (by simp [hi,r])]
  have e := a.regular _ m (by
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,z _ (mem_union_left _ hi),v i hi,sub_zero])
  have yl := sub_eq_zero.mp e
  have l0 := h _ t (by
    intro i hi
    rw [← w i (sub hi),← yl]
    exact z _ (mem_union_right _ hi))
  apply a.regular _ _ (fun _ t => z _ (mem_union_left _ t))
  rwa [yl,l0,zero_add]

theorem Eliminated.chain (a : Eliminated A Q B S) (b : Eliminated B R C T)
    (r : R ⊆ S) (t : T ⊆ S) : Eliminated A (Q ∪ R) C T := by
  refine ⟨disjoint_union_left.mpr ⟨a.away.mono_right t,b.away⟩,
    (a.union_iff r).mpr b.regular,?_⟩
  intro y hy
  obtain ⟨z,hz,v,w⟩ := b.lift _ hy
  obtain ⟨x,hx,j,k⟩ := a.lift _ ((hy.mono t).add (hz.mono r))
  refine ⟨z+x,(hz.mono subset_union_right).add (hx.mono subset_union_left),?_,?_⟩
  · intro i hi
    rw [← add_assoc]
    rcases mem_union.mp hi with u|u
    · exact j i u
    rw [k i (r u),v i u]
  intro i hi
  rw [← add_assoc,k i (t hi),w i hi]

end Schur
end NR15.Root
