import FastLDMI.Tier.Weak.Reset

/-! # Only the current problem's tests have singleton contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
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


def Blank (σ : V → V) (X : Matrix V V K) :=
  ∀ i, σ i = i → ∀ j, X i j = 0

def Rows (σ : V → V) (F : Matrix V V K) :=
  ∀ ⦃i j⦄, F i j ≠ 0 → σ i = i ∧ σ j ≠ j

def splice (F : Matrix V V K) := F - Fᵀ

def prices (σ : V → V) (q p : V → ℤ) (b : ℕ) :=
  fun i => if σ i = i then p i + b else q i

def attach (σ : V → V) (x : Store V K) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :=
  set x (prices σ x.q p b) (splice F + x.B)

theorem splice_alt (F : Matrix V V K) : Alt (splice F) := by
  constructor
  · intro i; simp [splice]
  intro i j; simp [splice]

theorem Blank.zero (v : Blank σ X) (a : Alt X) (k : σ j = j) (i : V) : X i j = 0 := by
  rw [a.skew,v _ k,neg_zero]

theorem Blank.tags (v : Blank σ X) (a : Alt X) : Aligned (tag σ) X := by
  intro i j n
  have p : σ i ≠ i := fun w => n (v _ w _)
  have q : σ j ≠ j := fun w => n (v.zero a w _)
  rw [tag,tag,if_neg p,if_neg q]

theorem Rows.left (a : Rows σ F) (p : σ i ≠ i) (j : V) : F i j = 0 :=
  by_contra fun n => p (a n).1

theorem Rows.right (a : Rows σ F) (p : σ j = j) (i : V) : F i j = 0 :=
  by_contra fun n => (a n).2 p

theorem Rows.off (a : Rows σ F) (p : σ i ≠ i) (q : σ j ≠ j) :
    splice F i j = 0 := by
  rw [splice,Matrix.sub_apply,transpose_apply,a.left p,a.left q,sub_self]

theorem Rows.at_single (a : Rows σ F) (p : σ i = i) (j : V) :
    splice F i j = F i j := by
  rw [splice,Matrix.sub_apply,transpose_apply,a.right p,sub_zero]

theorem Rows.between (a : Rows P.mate F) (z : Cache P Y All x L) :
    Between x.m (splice F) := by
  have h (i j : V) (k : x.m i = x.m j) : F i j = 0 := by
    by_contra e
    obtain ⟨u,v⟩ := a e
    have t := z.isolated trivial u trivial k.symm
    exact v (by rw [t,u])
  intro i j e
  rw [splice,Matrix.sub_apply,transpose_apply,h i j e,h j i e.symm,sub_self]

theorem Rows.price (a : Rows σ F)
    (b : ∀ i j, F i j ≠ 0 → 0 ≤ q i + q j) :
    Respects (-q) q (splice F) := by
  intro i j n
  rw [Pi.neg_apply]
  by_cases k : F i j = 0
  · have u : F j i ≠ 0 := fun w => n (by simp [splice,k,w])
    have := b j i u; omega
  have := b i j k;omega

end
end FastLDMI.Tier.Weak
