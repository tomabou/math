import NR15.Laurel.Map
import NR15.Laurel.Empty
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

structure Run (x y : Refill.File F) (σ : Spin.Session F (Fin n)) : Prop where
  length : σ.arg.1.1 = x.count
  dim : σ.arg.1.2.1 = n
  axes : ∀ i, (σ.axes i).val = i.val
  count : x.count = y.count
  laws : ∀ b < x.count, Law n x b
  fresh : ∀ b < x.count, Law n y b
  nested : ∀ b k, b ≤ k → k < x.count → ∀ i ∈ arm n x b, i ∈ arm n x k → arm n x b ⊆ arm n x k
  tier : Vote.Rated y n
  pin : ∀ b < x.count, (y.flags b).1 = σ.address b
  col : ∀ b < x.count, ∀ i : Fin n,
    y.vectors b i.val = Replace.unit F (σ.address b) i.val - (σ.result.1.1 b).2 i.val
  group : ∀ b < x.count, arm n y b = arm n x b
  cover : ∀ b < x.count, ∀ i, σ.group b i ↔ i ∈ arm n y b
  time : ∀ b < x.count, (y.flags b).2.2.2.1 = (x.flags b).2.2.2.1
  span : ∀ b < x.count, σ.duration b = (y.flags b).2.2.2.1
  target : ∀ b < x.count, σ.target b = (y.flags b).2.2.1

structure Same (n : ℕ) [NeZero n] (x y : Refill.File F) (b : ℕ) : Prop where
  pin : (x.flags b).1 = (y.flags b).1
  col : ∀ i : Fin n, x.vectors b i.val = y.vectors b i.val
  base : (x.flags b).2.2.1 = (y.flags b).2.2.1

def Tracks (n : ℕ) [NeZero n] (x y : Refill.File F) (Z : Set (Fin n)) (k : ℕ) :=
  ∀ b < k, (arm n x b ⊆ Z ∧ Same n x y b) ∨ Disjoint (arm n x b) Z

variable (r : Run x y σ)
include r

theorem Run.here (d : b < x.count) : σ.address b = (pivot n y b).val :=
  (r.pin b d).symm.trans (r.fresh b d).pin

theorem Run.chip (d : b < x.count) (i : Fin n) :
    (σ.result.1.1 b).2 i.val =
      Replace.unit F (y.flags b).1 i.val - y.vectors b i.val := by
  rw [r.col b d i,r.pin b d,sub_sub_cancel]

theorem Run.pair (d : b < x.count) (g : Same n x y b) :
    Vote.Match x y (Function.Embedding.refl (Fin n)) b b := by
  refine ⟨fun i => Set.ext_iff.mp (r.group b d) i,fun i _ => ⟨i,rfl⟩,fun i => ?_,(r.time b d).symm⟩
  rw [g.pin]
  rfl

theorem Run.test (a : k ∈ I) (u : Initial x n I)
    (ih : ∀ j < k, j ∈ I → Same n x y j) : Tracks n x y (arm n x k) k := by
  intro j d
  by_cases g : Disjoint (arm n x j) (arm n x k)
  · exact .inr g
  obtain ⟨i,h,f⟩ := Set.not_disjoint_iff.mp g
  exact .inl ⟨r.nested _ _ d.le (u.1 k a) i h f,ih j d (u.2.1 k a j d i f h)⟩


end NR15.Laurel
