import NR15.Root.LoanValue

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

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
include s

theorem Appeal.loan_start :
    k ∈ x.named ∧ k < x.link j ∧ x.link k < x.free ∧
    Below X (x.loan i j k r Z).cols x.link x.free (x.link k) k := by
  have p := h₀.good.1.via (h₀.touch s)
  have q := h₀.good.2.mem _ p
  refine ⟨p,h₀.before s,(h₀.good.all _).trans_lt (h₀.good.1.early _ p),
    from_left ?_ ?_⟩
  · intro l _ d; simp [loan,draft,shrink,clip,d.not_gt]
  intro l u d
  rw [(h₀.loan_ext s).values _ q]
  exact h₀.good.1.upper _ q _ u ((h₀.good.all _).trans d)

variable (p₁ : Call X (x.loan i j k r Z) k x.free k y M)
include p₁

theorem Appeal.loan_safe (m : l ∈ x.named) (d : x.link l = l) (t : k < l) :
    y.link l = l :=
  p₁.stop l ((h₀.loan_ext s).sub m) d t.le ((h₀.good.all _).trans_lt t).ne'
    (by change l ≠ x.link x.free
        rw [h₀.good.1.untouched _ h₀.good.1.new]; exact (h₀.good.1.early _ m).ne)

theorem Appeal.loan_next :
    Good X y ∧ y.link (x.link j) = x.link j ∧ y.link x.free ≤ k ∧
    Below X y.cols y.link (x.link j) (y.link x.free) k := by
  obtain ⟨v,w⟩ := p₁.endAt (h₀.loan_ok s)
  have q := h₀.before s
  have t : y.link x.free ≤ k := w ▸ v.all k
  refine ⟨v,h₀.loan_safe s p₁ h₀.early h₀.rightmost.fixed q,t,?_⟩
  have d : x.free ∈ y.named := p₁.ext.sub (mem_insert_self ..)
  intro l m g
  refine ⟨?_,v.1.upper _ (v.2.mem _ d) _ m (t.trans g)⟩
  rcases g.eq_or_lt with rfl|a
  · exact omitted (mem_cell.mpr ⟨m,w.trans (v.2.fixed _ d).symm⟩)
  have b := ((h₀.loan_ext s).trans p₁.ext).values _ h₀.early
  have p : x.cols (x.link j) l = 0 := s.aim.top.2.2 _ (mem_insert_of_mem m) a
  simp [trim,DP.skip,b,p]

end Sheet
end Symbol
end NR15.Root.Flag
