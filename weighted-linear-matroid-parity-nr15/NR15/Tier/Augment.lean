import NR15.Tier.Connectivity
import NR15.Tier.CofactorKernel
import NR15.Tier.Restriction

/-!
A proof-only augmentation adds two axes. They are paired together
in every tested label. The two legs of each original pair receive
distinct new coordinates. This permits even loops and dependent pairs.
All other dummy pairs are forbidden in the tested subcube.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior.Augment
open NR53.Wedge NR53.Skew Module Finset Active Sum
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R]

abbrev Rows (R : Type) := R ⊕ Bool
abbrev Extra (R : Type) := {p : Rows R × Rows R // p.1 ≠ p.2}
abbrev PairId (I R : Type) := I ⊕ Extra R

def anchor (I R : Type) : PairId I R := inr ⟨(inr false,inr true),by simp⟩

def pad (I R : Type) : Padding I (PairId I R) where
  f := inl
  fixed := {anchor I R}
  disj _ := by simp [anchor]
  inj := Sum.inl_injective

omit [DecidableEq I] [DecidableEq R] in
theorem many (I R : Type) : Nontrivial (PairId I R) := by
  refine ⟨anchor I R,inr ⟨(inr true,inr false),by simp⟩,?_⟩
  simp [anchor]

def embedRow (F R : Type) [Field F] : (R → F) →ₗ[F] Rows R → F where
  toFun v := Sum.elim v 0
  map_add' u v := by ext i; cases i <;> simp
  map_smul' t v := by ext i; cases i <;> simp

def dropRow (F R : Type) [Field F] : (Rows R → F) →ₗ[F] R → F where
  toFun v := v ∘ inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrix (A : I × Bool → R → F) : PairId I R × Bool → Rows R → F
  | (inl i,b) => embedRow F R (A (i,b)) + axis F (inr b)
  | (inr j,b) => axis F (if b then j.val.2 else j.val.1)

variable (A : I × Bool → R → F)

omit [DecidableEq I] in
theorem at_anchor (b : Bool) : matrix A (anchor I R,b) = axis F (inr b) := by
  cases b <;> rfl

omit [DecidableEq I] in
theorem packed [Fintype R] (odd : Fintype.card R % 2 = 1) : Packed (matrix A) := by
  constructor
  · intro r u n
    exact ⟨inr ⟨(r,u),n⟩,n,false,rfl,rfl⟩
  · simp [Rows]
    omega
  · simp [Rows]
    omega
  · rintro (i|j)
    · exact ⟨inr false,inr true,false,by simp [matrix,embedRow,axis],
        by simp [matrix,embedRow,axis],by simp [matrix,embedRow,axis]⟩
    · exact ⟨_,_,Pair.detect (A := matrix A) (i := inr j) ⟨j.property,false,rfl,rfl⟩⟩

theorem in_pad (s : Label I) (j : Extra R) :
    inr j ∈ (pad I R).lift s ↔ inr j = anchor I R := by
  simp [Padding.lift,pad]

theorem anchor_pad (s : Label I) : anchor I R ∈ (pad I R).lift s :=
  mem_union_left _ (mem_singleton_self _)

def restrict (v : PairId I R × Bool → F) (k : I × Bool) := v (inl k.1,k.2)

def unpack (F I R : Type) [Field F] : Space F (Rows R) (PairId I R) →ₗ[F] Space F R I where
  toFun x := (x.1.comp (embedRow F R),restrict x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

def extendCol (v : I × Bool → F) : PairId I R × Bool → F
  | (inl i,b) => v (i,b)
  | (inr j,b) => if inr j = anchor I R then -(∑ i, v (i,b)) else 0

def pack : Space F R I →ₗ[F] Space F (Rows R) (PairId I R) where
  toFun x := (x.1.comp (dropRow F R),extendCol x.2)
  map_add' x y := by
    refine Prod.ext rfl ?_
    funext k
    change extendCol (x.2 + y.2) k = extendCol x.2 k + extendCol y.2 k
    rcases k with ⟨i|j,b⟩
    · rfl
    · by_cases e : inr j = anchor I R <;> simp [extendCol,e,sum_add_distrib,add_comm]
  map_smul' t x := by
    refine Prod.ext rfl ?_
    funext k
    change extendCol (t • x.2) k = t • extendCol x.2 k
    rcases k with ⟨i|j,b⟩
    · rfl
    · by_cases e : inr j = anchor I R <;> simp [extendCol,e,Finset.mul_sum]

theorem col_anchor (v : I × Bool → F) (b : Bool) :
    extendCol v (anchor I R,b) = -(∑ i, v (i,b)) := by simp [extendCol,anchor]

theorem left (x : Space F R I) : unpack F I R (pack x) = x := by
  refine Prod.ext ?_ ?_
  · ext v
    rfl
  · funext k
    rfl

end NR15.Tier.Exterior.Augment
