import NR15.Root.OpenWire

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

theorem Appeal.source (m : l ∈ normal X) (n : lo x j l ≠ 0)
    (u : residue X x i j r l = 0) : Source X x (x.tag i j r) := by
  have p : hi X x i j l = r * lo x j l := sub_eq_zero.mp u
  refine ⟨h₀.mark r,?_⟩
  intro d
  have q := p.symm ▸ mul_ne_zero d n
  exact ⟨_,m,fun v => q (by change x.cols (x.link i) l = 0 at v; simp [hi,trim,DP.skip,v]),n⟩

theorem Appeal.from_silent (p : Silent X x.cols (lo x j) (residue X x i j r)
    (tag x i j r) x.live Z L) : Source X x (x.tag i j r) := by
  obtain ⟨_,m,v⟩ := p.present
  exact h₀.source m v (p.zero _ m)

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
include s

theorem Appeal.from_loud : Source X x (x.tag i j r) :=
  h₀.source s.aim.top.1 s.aim.top.2.1 (s.aim.zero _ s.aim.top.1 le_rfl)

theorem Appeal.loan_built : Built X (x.loan i j k r Z) x.free := by
  have e := h₀.loan_ext s
  have t : (x.loan i j k r Z).expression x.free = x.tag i j r := by
    simp [loan,draft,shrink]
  have v : (x.loan i j k r Z).cols x.free = x.clip i j k r := by
    simp [loan,draft,shrink]
  constructor
  · rw [t]; exact (h₀.from_loud s).ext e
  · rw [t]; exact ⟨h₀.good.1.early _ h₀.late,h₀.good.1.early _ h₀.early⟩
  rw [t,v]
  change ∀ l ∈ normal X, clip x i j k r l ≠ 0 →
    (x.loan i j k r Z).cols (x.link i) l ≠ 0 ∨
      (r ≠ 0 ∧ (x.loan i j k r Z).cols (x.link j) l ≠ 0)
  rw [e.values _ h₀.late,e.values _ h₀.early]
  intro l _ g
  by_cases a : x.cols (x.link i) l = 0
  · refine .inr ⟨?_,?_⟩ <;> intro d <;> apply g <;> simp [clip,d,a]
  exact .inl a

theorem Appeal.loan_grows : Grows X x (x.loan i j k r Z) := by
  refine ⟨h₀.loan_ext s,?_,?_⟩
  · intro l
    change l ∈ insert x.free x.named ↔ l ∈ x.named ∨ x.free ≤ l ∧ l < x.free+1
    rw [mem_insert]
    grind
  intro l m n
  obtain rfl := (mem_insert.mp m).resolve_right n
  exact h₀.loan_built s

end Sheet
end Symbol
end NR15.Root.Flag
