import NR15.Root.AfterPrint

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

open Submodule
def covered (w : Sequence I F) :=
  span F (Set.range (NR15.Flag.Ordered.TF.emitted w))

theorem covers {s : Sequence I F} {p : I → F}
    (h : ∀ g : I → F, Lost g s → g ⬝ᵥ p = 0) : p ∈ covered s := by
  by_contra n
  obtain ⟨φ,m,z⟩ := NR15.Flag.Ordered.outside n
  let g := (dotProductEquiv F I).symm φ
  have pr (x) : g ⬝ᵥ x = φ x := by
    rw [← dotProductEquiv_apply_apply]
    simp [g]
  have u : Lost g s := by
    intro t k
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp k
    rw [pr]
    exact z _ (subset_span ⟨i,rfl⟩)
  exact m ((pr _).symm.trans (h _ u))

def ratio (A : Columns F) (i j k : ℕ) := A i k / A j k

variable (c₀ : Canvas R V X D x v₀) (s₀ : Script X D x J y L)
include c₀ s₀

theorem Canvas.relative (q : Lost g₀ (sequence x y v₀ η L)) (m : i ∈ y.named)
    (h : k ∈ normal X) (t : y.cols (y.link i) k ≠ 0) :
    g₀ ⬝ᵥ compute x y v₀ i = ratio y.cols i (y.link i) k * (g₀ ⬝ᵥ compute x y v₀ (y.link i)) := by
  have r := (c₀.after s₀ q).2
  have f := c₀.issued.fits s₀.grow v₀ g₀
  have a := s₀.trace.change.2
  have eq (j) (u : j ∈ y.named) : assigned x y v₀ g₀ j k = y.cols j k := ((f.agree a u).nodes _ h).symm
  have v : k ∉ cell X y.link i := fun d =>
    t ((eq _ (r.mem _ m)).symm.trans (r.line m d))
  obtain ⟨l,w⟩ := r.old _ m
  have e := w _ (r.board.normal_sub h) v
  have d : ratio y.cols i (y.link i) k = l := by
    rw [ratio,← eq i m,← eq _ (r.mem _ m),e]
    exact mul_div_cancel_right₀ _ (fun z => t ((eq _ (r.mem _ m)).symm.trans z))
  rw [d]
  have q' : 1 ∉ cell X y.link i := fun u => r.board.one (r.board.left (mem_cell.mp u).1)
  simpa [assigned] using w _ r.board.second q'

theorem Canvas.reduction (m : i ∈ y.named)
    (h : k ∈ normal X) (t : y.cols (y.link i) k ≠ 0) :
    compute x y v₀ i - ratio y.cols i (y.link i) k • compute x y v₀ (y.link i) ∈
      covered (sequence x y v₀ η L) := by
  apply covers
  intro g q
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_eq_zero.mpr (c₀.relative s₀ q m h t)

theorem Canvas.relation (m : i ∈ x.named) (n : j ∈ x.named) (e : y.link i = j)
    (h : k ∈ normal X) (t : x.cols j k ≠ 0) :
    v₀ i - ratio x.cols i j k • v₀ j ∈ covered (sequence x y v₀ η L) := by
  have b := s₀.grow.ext
  have u : y.cols (y.link i) k ≠ 0 := by rwa [e,b.values _ n]
  have w := c₀.reduction (η:=η) s₀ (b.sub m) h u
  rwa [e,ratio,b.values _ n,b.values _ m,c₀.issued.start (mem_union_left _ n),
    c₀.issued.start (mem_union_left _ m)] at w

end Sheet
end Symbol
end NR15.Root.Flag
