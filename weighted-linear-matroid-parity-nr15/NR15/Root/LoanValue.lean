import NR15.Root.Clip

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

theorem no_more (h : Sweep F p out Z Z' L) : ∀ i ∈ Z', ¬p i := by
  induction h with
  | stop x => exact x
  | fire _ _ _ _ ih => exact ih

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
include s

theorem Appeal.loan_ext : Extends x (x.loan i j k r Z) := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  exact (shrink_ext w.sub).trans ((h₀.good.shrink w.sub).1.draft_ext ..)

theorem Appeal.loan_new (e : Fits (x.loan i j k r Z) B) :
    B x.free 1 = value B (x.tag i j r) ∧ ∀ l, l ≠ 1 → B x.free l = x.clip i j k r l := by
  have b : x.free ∈ (x.loan i j k r Z).named := mem_insert_self ..
  simpa [loan,draft,shrink] using e _ b

theorem Appeal.loan_value (e : Fits (x.loan i j k r Z) B)
    (g : Scene R V X Y B) (u : Y = keep Z B) :
    ∀ l ∈ R, B x.free l = trim X x.link B (x.link i) (x.link j) l - r * B (x.link j) l := by
  intro l m
  obtain ⟨b,t⟩ := h₀.loan_new s e
  by_cases q : l = 1
  · subst l
    have g₁ : 1 ∉ cell X x.link (x.link j) :=
      fun v => g.one (g.left (mem_cell.mp v).1)
    rw [b,Symbol.outside g₁]
    rfl
  rw [t _ q]
  have v := h₀.diff (r:=r) ((h₀.loan_ext s).fits e)
  by_cases h : l ∈ Y
  · obtain ⟨_,_,_,_,w⟩ := s.log
    have a : l ∈ Z := (mem_filter.mp (u ▸ h)).1
    have p := v _ (mem_union_right _ (w.sub a))
    change x.clip i j k r l = (trim X x.link B (x.link i) (x.link j) - r • B (x.link j)) l
    rw [← p]
    rcases lt_trichotomy l k with z|z|z
    · exact (h₀.difference s z).symm
    · exact False.elim (disjoint_left.mp g.disj (h₀.touch s) (z ▸ h))
    have o : residue X x i j r l = 0 := by
      by_contra c; exact no_more w _ a ⟨z,.inr c⟩
    simp [clip,z.not_gt,o]
  have h := g.region m h q
  exact (h₀.clipped s h).symm.trans (v _ (mem_union_left _ h))

end Sheet
end Symbol
end NR15.Root.Flag
