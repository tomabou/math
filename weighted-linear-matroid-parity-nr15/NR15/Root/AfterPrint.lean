import NR15.Root.WirePaint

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

theorem Printed.after (h : Printed X D x J y L)
    (a : ∀ i ∈ D, ∀ l ∈ R, l ≠ 1 → A i l = 0)
    (m : y.named ⊆ N) (t : Fits y A)
    (g : Registry R V X (keep D A) N A x.link) (d : keep D A = keep x.live A)
    (q : award A L = none) :
    keep D A = keep y.live A ∧ Registry R V X (keep D A) N A y.link := by
  induction h with
  | endAt _ => exact ⟨d,g⟩
  | @step x v y i j J L M f b ih =>
    have e := b.change.1
    have r := f.line _ _ _ A (e.sub.trans m) (e.fits t) a g d
    cases u : award A L with
    | none =>
      obtain ⟨_,w,c⟩ := r.lost u
      rw [award_right (show award A (raises {i} L) = none by rw [award_raise,u]; rfl)] at q
      exact ih m t c w q
    | some P =>
      rw [award_left (show award A (raises {i} L) = some (P ∪ {i}) by rw [award_raise,u]; rfl)] at q
      contradiction

theorem script_none (q : Lost g₀ (sequence x y v₀ η L)) :
    award (assigned x y v₀ g₀) L = none := by
  have u := predict_none q
  rwa [predicted,Option.map_eq_none_iff] at u

structure Canvas (R V X D : Finset ℕ) (x : Sheet F) (v : ℕ → I → F) : Prop where
  issued : Issued X D x
  native : Native x v
  backdrop : Backdrop R V X D x.named x.cols

variable (c₀ : Canvas R V X D x v₀) (s₀ : Script X D x J y L)
include c₀ s₀

theorem Canvas.after (p : Lost g₀ (sequence x y v₀ η L)) :
    let A := assigned x y v₀ g₀
    keep D A = keep y.live A ∧
    Registry (shell (X ∪ keep D A)) (X ∪ keep D A) X (keep D A) y.named A y.link := by
  have t := s₀.backdrop c₀.issued c₀.backdrop v₀ g₀
  exact s₀.trace.after (fun _ m _ v => t.lone _ m _ (t.pruning.rows v))
    (Subset.refl _) (c₀.issued.fits s₀.grow v₀ g₀)
    (s₀.beginning c₀.issued c₀.backdrop v₀ g₀ c₀.native)
    (by rw [c₀.issued.live]) (script_none p)

theorem Canvas.dedicated (m : i ∈ D) (d : i ∉ y.live)
    (p : Lost g₀ (sequence x y v₀ η L)) : g₀ ⬝ᵥ v₀ i = 0 := by
  have u := (c₀.after s₀ p).1
  by_contra q
  have h : assigned x y v₀ g₀ i 1 ≠ 0 := by
    simpa [assigned,c₀.issued.start (mem_union_right x.named m)] using q
  have e : i ∈ keep D (assigned x y v₀ g₀) := mem_filter.mpr ⟨m,h⟩
  rw [u] at e
  exact d (mem_filter.mp e).1

end Sheet
end Symbol
end NR15.Root.Flag
