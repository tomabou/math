import FastLDMI.Tier.WeakPrice.Rename

/-! # Splicing all tested pairs of blocks in parallel -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}


def join (y : Store V K) (g k : V → V) (X : Matrix V V K) :=
  Tiny.setB y (Sectional.enter g k X + y.B)

theorem enter_congr (e : Merges g k) (a : Aligned g A) (X : Matrix V V K) :
    Sectional.enter g k (Table.inBasis A X) = Table.inBasis A (Sectional.enter g k X) := by
  rw [Sectional.enter,diagonal_change a,diagonal_change (a.coarser e),Sectional.enter]
  simp only [Table.inBasis,Matrix.mul_sub,Matrix.sub_mul]

theorem enter_align (e : Merges g k) (X : Matrix V V K) :
    Aligned k (Sectional.enter g k X) := by
  intro i j n
  by_contra z
  have a : g i ≠ g j := fun d => z (e d)
  exact n (by rw [Sectional.enter,Matrix.sub_apply,diagonal_out z,diagonal_out a,sub_self])

theorem join_law (u : IsUnit A.det) (e : Merges g k) (a : Aligned g A) (X : Matrix V V K)
    (L : Polar.Change V K) :
    slide (Sectional.enter g k (Table.inBasis A X)) * cast A (Sectional.diagonal g X) L =
      cast A (Sectional.diagonal k X) L := by
  have t : Aᵀ * Table.inBasis A (Sectional.enter g k X) * A = Sectional.enter g k X := by
    rw [Table.inBasis,←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,nonsing_inv_mul _ u,
      transpose_one,Matrix.one_mul,Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.mul_one]
  rw [enter_congr e a,cast,←Matrix.mul_assoc,slide_basis u,t,Matrix.mul_assoc,
    ←Matrix.mul_assoc (slide _),slide_mul,Sectional.enter,sub_add_cancel,cast]

theorem Context.joined (v : Context P Q Y x y L M X A g)
    (e : Merges g k) (a : Alt X) (h : Blank P.mate X)
    (t : Respects (-y.q) y.q (Sectional.enter g k (Table.inBasis A X))) :
    Context P Q Y x (join y g k (Table.inBasis A X)) L M X A k := by
  have l := group_cut v.here
  have f := enter_between e (Table.inBasis A X)
  have p : Between y.m (Sectional.enter g k (Table.inBasis A X)) :=
    fun i j d => f i j (l d)
  have s := Tiny.prepend v.now (enter_alt _ _ (Table.inBasis_alt a _)) p t
  refine ⟨v.old,s,v.mates,v.offsets,v.monotone,fun _ _ r => e (v.fibers r),
    ⟨?_,fun i => e (v.here.root i)⟩,v.unit,v.groups.coarser e,v.fixed,?_,?_⟩
  · have w : LocalTo k (Sectional.enter g k (Table.inBasis A X)) := enter_align e _
    exact w.add ((show Aligned g y.B from v.here.contact).coarser e)
  · intro i b j
    change (Sectional.enter g k (Table.inBasis A X) + y.B) i j = _
    rw [Matrix.add_apply,enter_blank (blank_basis h v.fixed v.unit) _ _ _ b,v.blank _ b,add_zero]
  change slide (Sectional.enter g k (Table.inBasis A X) + y.B) * M = _
  rw [←slide_mul,Matrix.mul_assoc,v.law]
  exact join_law v.unit e v.groups X L

end
end FastLDMI.Tier.WeakPrice
