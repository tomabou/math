import NR15.Root.Straight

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

def clip (x : Sheet F) (i j k : ℕ) (r : F) : Col F :=
  fun l => if l < k then x.cols (x.link i) l - r * x.cols (x.link j) l else 0

def loan (x : Sheet F) (i j k : ℕ) (r : F) (Z : Finset ℕ) : Sheet F :=
  (x.shrink Z).draft (x.clip i j k r) (x.tag i j r)

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
include s

theorem Appeal.touch : k ∈ X := s.aim.touched s.present

theorem Appeal.before : k < x.link j :=
  lt_of_not_ge fun e => s.aim.top.2.1 (h₀.good.1.upper _ h₀.early _ (h₀.touch s) e)

theorem Appeal.outside (m : l < k) : l ∉ cell X x.link (x.link j) := by
  intro g
  have v := h₀.good.2.representative h₀.early g
  rw [h₀.rightmost.fixed] at v
  exact (m.trans (h₀.before s)).not_ge v

theorem Appeal.difference (m : l < k) :
    residue X x i j r l = x.clip i j k r l := by
  simp only [residue,hi,lo,clip,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Symbol.outside (h₀.outside s m),if_pos m]

theorem Appeal.clipped (m : l ∈ normal X) :
    residue X x i j r l = x.clip i j k r l := by
  by_cases h : l < k
  · exact h₀.difference s h
  rw [s.aim.zero _ m (not_lt.mp h),clip,if_neg h]

theorem Appeal.colored (u : r ≠ 0) : x.ink (x.link i) = x.ink (x.link j) := by
  apply h₀.match_ r s.aim.top.1 s.aim.top.2.1 _ u
  exact sub_eq_zero.mp (s.aim.zero _ s.aim.top.1 le_rfl)

theorem Appeal.loan_ok : Good X (x.loan i j k r Z) := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  apply (h₀.good.shrink w.sub).add
  · simp [clip,h₀.good.1.placeholder]
  · obtain ⟨l,m,t⟩ := s.present
    exact ⟨l,m,by rwa [← h₀.clipped s m]⟩
  intro l m t
  change x.ink (x.link i) = x.paint l
  by_cases d : x.cols (x.link i) l = 0
  · have v : r ≠ 0 ∧ x.cols (x.link j) l ≠ 0 := by
      by_contra! p
      apply t
      by_cases u : r = 0
      · simp [clip,d,u]
      simp [clip,d,p u]
    exact (h₀.colored s v.1).trans (h₀.good.1.match_ _ h₀.early _ m v.2)
  exact h₀.good.1.match_ _ h₀.late _ m d

end Sheet
end Symbol
end NR15.Root.Flag
