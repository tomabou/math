import NR15.Root.RefundStraight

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

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
  (p₁ : Call X (x.loan i j k r Z) k x.free k y M)
  (v : Single X (x.loan i j k r Z) k x.free y M)
include s p₁ v

variable (p₂ : Call X y (x.link j) x.free k z H₀) (w : Single X y (x.link j) x.free z H₀)
include p₂ w

omit w p₁ p₂ v in
theorem Appeal.loan_refund
    (p : Refund (x.loan i j k r Z) y
      (max ((x.loan i j k r Z).link k) ((x.loan i j k r Z).link x.free)) M) :
    Refund (x.loan i j k r Z) y x.free M := by
  obtain ⟨_,_,u,_⟩ := h₀.loan_start s
  have n : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  rwa [n,max_eq_right (show (x.loan i j k r Z).link k ≤ x.free from u.le)] at p

omit w v in
theorem Appeal.refund_cost {A B : Log F}
    (m : M = A ++ e::B)
    (u : y.account + y.lights (A++B) + 2 * (x.loan i j k r Z).black x.free ≤
      (x.loan i j k r Z).account) :
    (z.join (x.link i) (z.link (x.link j))).account +
      z.lights (A++B) + z.lights H₀ + 2*x.black (x.link i) ≤ x.account := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  obtain ⟨_,a,b,_⟩ := h₀.loan_next s p₁
  obtain ⟨_,_,q,g,l⟩ := h₀.loan_pair s p₁ p₂
  have h := account_join g l q
  have d := (h₀.loan_ext s).trans p₁.ext
  rw [(d.trans p₂.ext).black h₀.late] at h
  have c : x.charged (tag x i j r) ≤ x.black (x.link j) := by
    by_cases g : r = 0
    · simp [charged,tag,g]
    simp [charged,tag,g,black,h₀.colored s g]
  have f := (h₀.good.shrink w.sub).draft_account (x.clip i j k r) (x.tag i j r)
  change (x.loan i j k r Z).account = x.account + 2 * x.black (x.link i)
    + x.charged (x.tag i j r) at f
  have v := p₂.paid
  have o : (x.loan i j k r Z).black x.free = x.black (x.link i) :=
    draft_black (x.shrink Z) (x.clip i j k r) (x.tag i j r)
  rw [o,f] at u
  rw [a,max_eq_left (b.trans (h₀.before s).le),d.black h₀.early] at v
  have q' := p₁.declared
  rw [m] at q'
  rw [p₂.ext.lights q'.drop]
  omega

theorem Appeal.shift_refund (u : Grows X (x.loan i j k r Z) y)
    (p : Refund (x.loan i j k r Z) y x.free M) :
    Refund x (z.join (x.link i) (z.link (x.link j))) (x.link i)
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,_,_,_,g⟩ := s.log
  apply Refund.raise
  apply Refund.sweep _ g (Subset.refl _)
  obtain ⟨A,a,B,e,t,d⟩ := p
  refine ⟨raises {k} A,(a.1,a.2 ∪ {k}),raises {k} B ++ H₀,
    by simp [raises,e],?_,?_⟩
  · intro θ m h
    have r₀ : Listens x z θ := m
    have r₁ := r₀.prefix p₂.ext
    obtain ⟨m₁,m₂,m₃⟩ := h₀.loan_primary s v e u r₁ h t (r₁.prefix p₁.ext)
    exact ⟨m₁.raise _,m₂,(m₃.raise _).add (h₀.loan_later s p₁ v p₂ w h r₀)⟩
  rw [← List.append_assoc,lights_append,lights_append,lights_raise,lights_raise,← lights_append,
    ← add_assoc]
  exact h₀.refund_cost s p₁ p₂ e d

end Sheet
end Symbol
end NR15.Root.Flag
