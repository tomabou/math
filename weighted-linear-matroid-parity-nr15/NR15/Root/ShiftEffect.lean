import NR15.Root.LoanNext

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

variable (p₁ : Call X (x.loan i j k r Z) k x.free k y M)
include p₁

variable (p₂ : Call X y (x.link j) x.free k z H₀)
include p₂

theorem Appeal.loan_safe' (m : l ∈ x.named) (d : x.link l = l) (t : k < l)
    (a : l ≠ x.link j) : z.link l = l := by
  obtain ⟨_,p,q,_⟩ := h₀.loan_next s p₁
  exact p₂.stop l (p₁.ext.sub ((h₀.loan_ext s).sub m)) (h₀.loan_safe s p₁ m d t)
    t.le (by rwa [p]) (q.trans_lt t).ne'

theorem Appeal.loan_pair :
    Good X z ∧ z.link (x.link i) = x.link i ∧ z.link (x.link j) < x.link i ∧
    x.link i ∈ z.lead ∧ z.link (x.link j) ∈ z.lead := by
  have t := p₂.result (h₀.loan_next s p₁).1
  have e := (h₀.loan_ext s).trans (p₁.ext.trans p₂.ext)
  have p := h₀.loan_safe' s p₁ p₂ h₀.late h₀.leftmost.fixed
    ((h₀.before s).trans h₀.order) h₀.order.ne'
  exact ⟨t,p,(t.all _).trans_lt h₀.order,t.2.leaders_iff.mpr ⟨e.sub h₀.late,p⟩,
    t.2.self_mem (e.sub h₀.early)⟩

theorem Appeal.shift_effect :
    Effect X x i j (z.join (x.link i) (z.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,a,b,_,_⟩ := h₀.loan_pair s p₁ p₂
  have l₁ := p₁.ext.trans p₂.ext
  have e := (h₀.loan_ext s).trans l₁
  refine ⟨⟨e.trans (join_ext ..),p₂.page.join (e.sub h₀.late)⟩,?_⟩
  intro R V Y N A u f g w
  have v := l₁.fits f
  have t := (h₀.loan_ext s).fits v
  have m := e.sub.trans u
  exact g.shift w (m h₀.src) (m h₀.dst) (t.replay h₀.good h₀.src h₀.left)
    (t.replay h₀.good h₀.dst h₀.right) (e.merge.coarsens _) a b
    (u (l₁.sub (show x.free ∈ (x.loan i j k r Z).named from mem_insert_self ..)))
    (s.cast (t.copy h₀.good) (t.agree h₀.good h₀.early) (h₀.diff t))
    (h₀.loan_value s v g.board)
    (p₁.line _ _ _ _ _ (p₂.ext.sub.trans u) (p₂.ext.fits f) g)
    (p₂.line _ _ _ _ _ u f)

end Sheet
end Symbol
end NR15.Root.Flag
