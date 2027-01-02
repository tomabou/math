import NR15.Root.MarkedTest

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


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

variable (t₀ : Test X D x i j y L)
include t₀

theorem Test.feed (g : Good X x) : Feed X D x i j y L := by
  induction t₀ with
  | swap _ ih => exact ih.swap
  | same m v t => exact .same g m v t
  | call m v _ p _ => exact .call g m v p
  | fired m q o c => exact .direct g m q o c
  | removed m q => exact .removed g m q
  | only m v => exact .only g m v

theorem Test.growth (d : x.live ⊆ D) : Growth X D x i j y L := by
  induction t₀ with
  | swap _ ih => exact ih
  | same | removed | only => exact ⟨.refl _ _,by simp [Licensed]⟩
  | call _ _ _ _ w => exact w.2 D d
  | fired m q o c =>
    refine ⟨.same (shrink_ext (erase_subset ..)) rfl rfl,?_⟩
    intro e p
    obtain rfl := List.mem_singleton.mp p
    exact .inr ⟨m,rfl⟩

theorem Test.lead : y.lead ⊆ x.lead := by
  induction t₀ with
  | swap _ ih => exact ih
  | call _ _ _ _ w => exact w.1.1.1.weak
  | fired | same | removed | only => exact Subset.refl _

theorem Test.stays (m : k ∈ x.lead) (a : ceiling X ≤ k)
    (u : x.link i ≠ k) (v : x.link j ≠ k) (g : Good X x) :
    k ∈ y.lead := by
  induction t₀ with
  | swap _ ih => exact ih v u
  | call _ _ _ p w =>
    obtain ⟨d,b⟩ := g.2.leaders_iff.mp m
    exact (p.result g).2.leaders_iff.mpr
      ⟨p.ext.sub d,p.stop _ d b a u.symm v.symm⟩
  | fired | same | removed | only => exact m

theorem Test.muted (g : Good X x) (m : ceiling X ≤ k)
    (p : Alone x k θ) (q : Listens x y θ)
    (u : x.link i ≠ k) (v : x.link j ≠ k) : Stops θ L := by
  induction t₀ with
  | swap _ ih => exact ih q v u
  | @call i j y L a b _ _ w =>
    exact w.1.1.2 (ceiling X) (Earlier.both (before_limit _ _ _ _) (before_limit _ _ _ _))
      θ ⟨p.dedicated,fun _ t d => p.solo _ t (d.trans_le m).ne,
        p.solo _ (g.2.self_mem a) u,p.solo _ (g.2.self_mem b) v⟩ q
  | fired _ h _ _ => simp [Stops,Sheet.fired,direct,route,p.dedicated _ h]
  | same | removed | only => simp [Stops]

theorem Test.distinct (u : i ∉ D) (v : j ∉ D) (h : x.link i ≠ x.link j) :
    Details X x i j y L ∧ Call X x i j (ceiling X) y L := by
  induction t₀ with
  | swap _ ih =>
    obtain ⟨a,b⟩ := ih v u h.symm
    exact ⟨(details X).swap a,b.swap⟩
  | same _ _ t => exact False.elim (h t)
  | call _ _ _ p w => exact ⟨w,p⟩
  | fired m _ _ _ | removed m _ | only m _ => exact False.elim (u m)

end Sheet
end Symbol
end NR15.Root.Flag
