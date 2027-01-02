import NR15.Root.MdMeasure
import NR15.Root.MdCyclePartial
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)

variable {f : ℕ → ℕ}
namespace Link
variable (w : Link x y n f I)
  (src : Complete n x) (dst : Complete n y)
  (e : ∀ i ∈ I, arm n x i = arm n y (f i))

include w src dst e
theorem early_at (r : k ∈ I) (q : NR15.Pine.Earlier n x.tape (arm n x k) x.count) :
    NR15.Pine.Earlier n y.tape (arm n y (f k)) y.count := by
  intro t p s h a b d sub₀ sub₁
  change arm n y p ⊆ arm n y (f k) at sub₀
  change arm n y s ⊆ arm n y (f k) at sub₁
  have l : s < f k := by
    by_contra! z
    have g := (dst.law _ (b.bound.trans_le h)).inside
    have t := dst.nested _ _ z (b.bound.trans_le h) _ (sub₁ g) g
    have u := (dst.law _ (a.bound.trans_le h)).inside
    exact Set.disjoint_left.mp (a.end_at _ d b.bound) u (t (sub₀ u))
  have cover {i : ℕ} (z : i < f k) (m : arm n y i ⊆ arm n y (f k)) :
      ∃ j < k, ¬Disjoint (arm n x j) (arm n x k) ∧ f j = i := by
    have u := (dst.law i (z.trans (w.last _ r))).inside
    apply w.all _ r _ z
    rw [e _ r]
    exact Set.not_disjoint_iff.mpr ⟨_,u,m u⟩
  obtain ⟨i,ik,mi,rfl⟩ := cover (d.trans l) sub₀
  obtain ⟨j,jk,mj,rfl⟩ := cover l sub₁
  have ij : i < j := by
    rcases lt_trichotomy i j with g|rfl|g
    · exact g
    · exact (lt_irrefl _ d).elim
    exact (d.not_ge (w.order _ r _ _ g ik mj mi).le).elim
  have fi := e _ (w.kept _ r _ ik mi).1
  have fj := e _ (w.kept _ r _ jk mj).1
  have top : Top n x.tape (j+1) i := by
    refine ⟨Nat.lt_succ_of_lt ij,?_⟩
    intro z r₁ r₂
    change Disjoint (arm n x i) (arm n x z)
    by_contra v
    obtain ⟨u,w₁,w₂⟩ := Set.not_disjoint_iff.mp v
    have nz : ¬Disjoint (arm n x z) (arm n x k) :=
      Set.not_disjoint_iff.mpr ⟨u,w₂,src.nests _ _ ik (w.first _ r) mi w₁⟩
    have e₁ := w.order _ r _ _ r₁ (lt_of_le_of_lt (Nat.le_of_lt_succ r₂) jk) mi nz
    have e₂ : f z ≤ f j := by
      rcases (Nat.le_of_lt_succ r₂).eq_or_lt with rfl|a
      · exact le_rfl
      exact (w.order _ r _ _ a jk nz mj).le
    apply Set.disjoint_left.mp (a.end_at _ e₁ (e₂.trans_lt b.bound))
    · exact fi ▸ w₁
    change u ∈ arm n y (f z)
    exact e _ (w.kept _ r _ (lt_of_le_of_lt (Nat.le_of_lt_succ r₂) jk) nz).1 ▸ w₂
  change ∃ i' ∈ arm n y (f i), ∀ j' ∈ arm n y (f j), j' < i'
  rw [← fi,← fj]
  exact q (jk.trans (w.first _ r))
    top (terminal n x.tape j) ij
    (src.nests _ _ ik (w.first _ r) mi)
    (src.nests _ _ jk (w.first _ r) mj)

end Link
end NR15.Root.Migrate

namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
/-- The order of subbranches inside any low slot is preserved.
Different maximal low slots need not be sorted against one another. -/
def LightOrder {F : Type} [Field F] [DecidableEq F] (n : ℕ) (κ : Replace.Packet F) (lit : Mem Bool) (N H a : ℕ) :=
  ∀ k < κ.1, ¬ Slice.heavy n κ lit (Slice.sort N H a) k →
    NR15.Pine.Earlier n κ (Old.area n κ k) κ.1
end NR15.Root.Cargo

