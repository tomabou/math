import NR15.Root.Relative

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

open Submodule Module
open NR15.Flag.Ordered.TF (emitted)

abbrev Slots (w : Sequence I F) (y : Sheet F) :=
  Fin w.length ⊕ (↥y.lead ⊕ ↥y.live)
def roster (x y : Sheet F) (v : ℕ → I → F) (w : Sequence I F) : Slots w y → I → F
  | .inl i => emitted w i
  | .inr (.inl i) => compute x y v i.val
  | .inr (.inr i) => v i.val

def Full (x : Sheet F) (D : Finset ℕ) (v : ℕ → I → F) :=
  ⊤ ≤ span F (v '' (↑(x.named ∪ D) : Set ℕ))

theorem earlier (x y : Sheet F) (v : ℕ → I → F) (w : Sequence I F) :
    covered w ≤ span F (Set.range (roster x y v w)) :=
  span_mono (Set.range_subset_iff.mpr fun i => ⟨Sum.inl i,rfl⟩)

variable (c₀ : Canvas R V X D x v₀) (s₀ : Script X D x J y L)
include c₀ s₀

theorem Canvas.full (m : Full x D v₀) :
    ⊤ ≤ span F (Set.range (roster x y v₀ (sequence x y v₀ η L))) := by
  let w := sequence x y v₀ η L
  let U := span F (Set.range (roster x y v₀ w))
  apply m.trans
  apply span_le.mpr
  rintro _ ⟨i,h,rfl⟩
  rcases mem_union.mp h with b|d
  · have n := s₀.grow.ext.sub b
    have t := s₀.trace.change.2
    obtain ⟨k,g,a⟩ := t.1.normal _ (t.2.mem _ n)
    have p : compute x y v₀ (y.link i) ∈ U :=
      subset_span ⟨Sum.inr (Sum.inl ⟨_,t.2.self_mem n⟩),rfl⟩
    have q : compute x y v₀ i - ratio y.cols i (y.link i) k • compute x y v₀ (y.link i) ∈ U :=
      earlier _ _ _ _ (c₀.reduction (η:=η) s₀ n g a)
    have z := U.add_mem q (U.smul_mem (ratio y.cols i (y.link i) k) p)
    rwa [sub_add_cancel,c₀.issued.start (mem_union_left _ b)] at z
  by_cases t : i ∈ y.live
  · exact subset_span ⟨Sum.inr (Sum.inr ⟨_,t⟩),rfl⟩
  exact earlier _ _ _ _ (covers (fun _ q => c₀.dedicated s₀ d t q))

theorem Canvas.free (m : Full x D v₀) (u : x.potential ≤ Fintype.card I) :
    LinearIndependent F (roster x y v₀ (sequence x y v₀ η L)) := by
  have h := c₀.full (η:=η) s₀ m
  apply linearIndependent_of_top_le_span_of_card_eq_finrank h
  refine le_antisymm ?_ (finrank_le_of_span_eq_top (top_unique h))
  rw [finrank_pi]
  have t := s₀.trace.cost.1.trans u
  unfold potential at t
  simp only [Slots,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,sequence,List.length_map]
  omega

theorem Canvas.survive (m : Full x D v₀) (u : x.potential ≤ Fintype.card I)
    (r : i ∈ y.lead) : compute x y v₀ i ∉ covered (sequence x y v₀ η L) := by
  let w := sequence x y v₀ η L
  let l : Slots w y := Sum.inr (Sum.inl ⟨i,r⟩)
  have q := c₀.free (η:=η) s₀ m u
  intro t
  apply linearIndependent_iff_notMem_span.mp q l
  refine span_mono ?_ t
  rintro _ ⟨k,rfl⟩
  exact ⟨Sum.inl k,by simp [l],rfl⟩

theorem Canvas.visible (m : Full x D v₀) (u : x.potential ≤ Fintype.card I)
    (r : i ∈ y.lead) (a : i ∈ x.named) :
    v₀ i ∉ covered (sequence x y v₀ η L) := by
  have t := c₀.survive (η:=η) s₀ m u r
  rwa [c₀.issued.start (mem_union_left _ a)] at t

end Sheet
end Symbol
end NR15.Root.Flag
