import NR15.Root.Horizon
import NR15.Flag.OrderedPrimary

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

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

variable {A₀ B₀ C₀ : Sequence I F} {u₀ : Note I F}

variable {f₀ : I → F} {ρ : I → ℕ} {D₁ E₁ : Sequence I F}
  {C : Block I F} {l₀ : I} {u U₁ : List I}
  {Rₚ : Real I (PathList I F)} {Uₚ : Cards I (PathList I F)} {T₁ : PathList I F}

open NR15.Flag.Ordered.TF (priorSpan emitted Delivery Primary Finishes)
open Submodule

theorem before (w : Sequence I F) (p : Fin w.length) :
    priorSpan w p = covered (w.take p.val) := by
  unfold priorSpan NR15.Tier.before covered
  congr 1
  ext l
  simp only [Set.mem_image,Set.mem_setOf_eq,id_eq,Set.mem_range]
  constructor
  · rintro ⟨i,t,rfl⟩
    have m : i.val < (w.take p.val).length := by
      rw [List.length_take]; exact lt_min t i.isLt
    exact ⟨⟨_,m⟩,by simp [emitted,List.get_eq_getElem]⟩
  rintro ⟨i,rfl⟩
  have t := i.isLt.trans_eq (List.length_take (l:=w) (i:=p.val))
  exact ⟨⟨i.val,(lt_min_iff.mp t).2⟩,(lt_min_iff.mp t).1,
    by simp [emitted,List.get_eq_getElem]⟩

theorem locate (q : A₀ = B₀ ++ u₀ :: C₀) (p : Fin A₀.length) (l : p.val = B₀.length) :
    priorSpan A₀ p = covered B₀ ∧ A₀.get p = u₀ := by
  subst A₀
  rw [before,l,List.take_left]
  exact ⟨rfl,by simp [List.get_eq_getElem,l]⟩

theorem primary (q : A₀ = B₀ ++ u₀ :: C₀) (p : Fin A₀.length) (l : p.val = B₀.length)
    (m : Lost (axis F k₀) B₀) (e : u₀.1 k₀ = 1) : Primary A₀ k₀ p := by
  constructor
  · rw [emitted,(locate q p l).2,e]; exact one_ne_zero
  intro j t
  have h : j.val < B₀.length := by rw [← l]; exact t
  subst A₀
  have d : ((B₀ ++ u₀::C₀).get j) ∈ B₀ := by
    rw [List.get_eq_getElem,List.getElem_append_left h]
    exact List.getElem_mem _
  have z := m _ d
  rwa [dotProduct_comm,dot_axis] at z

theorem splice (a : Sequence I F) :
    covered A₀ ≤ covered (A₀++a) := by
  apply span_mono
  rintro _ ⟨i,rfl⟩
  have e : A₀.get i ∈ A₀ ++ a := List.mem_append_left _ (List.get_mem ..)
  obtain ⟨j,h⟩ := List.mem_iff_get.mp e
  exact ⟨j,congrArg Prod.fst h⟩

theorem delivery (q : A₀ = B₀ ++ u₀ :: C₀) (p : Fin A₀.length) (l : p.val = B₀.length)
    (t : r ≠ 0) (v : g₀ k₀ = 0) (a : g₀ ∉ covered B₀)
    (c : u₀.1 = axis F k₀ - r • g₀) :
    Delivery A₀ p k₀ g₀ (-r) := by
  obtain ⟨s,d⟩ := locate q p l
  refine ⟨neg_ne_zero.mpr t,v,by rwa [s],1,one_ne_zero,?_⟩
  rw [d,c,one_smul,neg_smul,← sub_eq_add_neg,sub_self]
  exact zero_mem _

end Sheet
end Symbol
end NR15.Root.Flag
