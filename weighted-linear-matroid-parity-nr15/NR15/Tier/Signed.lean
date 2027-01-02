import NR15.Tier.General
import NR15.Tier.Submatrix

/-! Interpret a bipartite kernel in the common cofactor space. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Sum Matrix
variable {F R I C : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype R]
  [Fintype C] [Fintype I] {A : I × Bool → R → F}
  {s : Label I} {tag : C → I × Bool}

def read (d : Dual F (R → F)) (i : R) := d (axis F i)

def write (v : R → F) : Dual F (R → F) where
  toFun u := u ⬝ᵥ v
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

theorem read_write (v : R → F) : read (write v) = v := by
  ext i
  simp [read,write,axis]

theorem write_read (d : Dual F (R → F)) : write (read d) = d := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  apply axis_span
  intro i
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun (read_write (read d)) i))

def encode (F R : Type) [Field F] [Fintype R] (tag : C → I × Bool) :
    (R ⊕ C → F) →ₗ[F] Space F R I where
  toFun v := (write (v ∘ inl),gather F tag (v ∘ inr))
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext i
      change _ ⬝ᵥ ((x + y) ∘ inl) = _ ⬝ᵥ (x ∘ inl) + _ ⬝ᵥ (y ∘ inl)
      exact dotProduct_add _ _ _
    · exact map_add (gather F tag) (x ∘ inr) (y ∘ inr)
  map_smul' t x := by
    refine Prod.ext ?_ ?_
    · ext i
      exact dotProduct_smul t i (x ∘ inl)
    · exact map_smul (gather F tag) t (x ∘ inr)

def decode (F R : Type) [Field F] [DecidableEq R] (tag : C → I × Bool) :
    Space F R I →ₗ[F] (R ⊕ C → F) where
  toFun v := Sum.elim (read v.1) (v.2 ∘ tag)
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' t x := by ext i; cases i <;> rfl

structure Names (s : Label I) (tag : C → I × Bool) : Prop where
  inj : Function.Injective tag
  range : ∀ i b, (i,b) ∈ Set.range tag ↔ i ∈ s

omit [DecidableEq R] in
theorem Names.valid (h : Names s tag) (A : I × Bool → R → F) (x : R ⊕ C → F) :
    nullspace (bipartite (Matrix.of (fun r c => A (tag c) r))) x ↔
      Null A s (encode F R tag x) := by
  let M := Matrix.of (fun r c => A (tag c) r)
  let y := encode F R tag x
  have primal : extend A y.2 = M *ᵥ (x ∘ inr) := by
    change extend A (gather F tag (x ∘ inr)) = _
    rw [extend_gather]
    ext r
    change (∑ k, x (inr k) • A (tag k)) r = _
    simp [M,mulVec,dotProduct,mul_comm]
  have dual (c : C) : y.1 (A (tag c)) = (Mᵀ *ᵥ (x ∘ inl)) c := rfl
  have sp : Sparse s y.2 :=
    fun i n b => gather_miss (mt (h.range i b).mp n) (x ∘ inr)
  rw [nullspace,bipartite_iff]
  constructor
  · rintro ⟨p,q⟩
    refine ⟨?_,sp,primal.trans p⟩
    intro i hi b
    obtain ⟨c,hc⟩ := (h.range _ b).mpr hi
    rw [← hc]
    exact (dual c).trans (congrFun q c)
  · intro k
    refine ⟨primal.symm.trans k.primal,?_⟩
    ext c
    rw [← show _ = _ from dual c]
    exact k.dual (tag c).1 ((h.range _ (tag c).2).mp ⟨c,rfl⟩) (tag c).2

theorem Names.kernel (h : Names s tag) (A : I × Bool → R → F) :
    OnKernel (nullspace (bipartite (Matrix.of (fun r c => A (tag c) r)))) (Null A s)
      (encode F R tag) (decode F R tag) := by
  have inv (y : Space F R I) (hy : Null A s y) :
      encode F R tag (decode F R tag y) = y := by
    refine Prod.ext (write_read y.1) ?_
    exact gather_pull h.inj y.2 (fun ⟨i,b⟩ n => hy.sparse _ (mt (h.range i b).mpr n) b)
  refine ⟨fun x => (h.valid A x).mp,?_,?_,inv⟩
  · intro y hy
    apply (h.valid A _).mpr
    rwa [inv y hy]
  · intro x _
    ext j
    cases j with
    | inl r => exact congrFun (read_write (x ∘ inl)) r
    | inr c => exact gather_tag h.inj _ c

end NR15.Tier.Exterior
