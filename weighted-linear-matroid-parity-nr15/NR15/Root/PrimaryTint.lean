import NR15.Root.PrimaryLoan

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
    {A B : Columns F} {a b d : Col F} {i j k n : ℕ} {r : F}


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

variable (p₂ : Call X y (x.link j) x.free k z H₀) 
include p₂

variable (c : Clear x (z.join (x.link i) (z.link (x.link j))) (x.link i) (x.link j))
include c

theorem Appeal.loan_steady :
    x.ink (x.link j) ≠ x.ink (x.link i) ∧
    x.ink (y.link k) ≠ x.ink (x.link i) := by
  obtain ⟨d,f,e,_⟩ := h₀.loan_next s p₁
  obtain ⟨m,_,q,t,n⟩ := h₀.loan_pair s p₁ p₂
  have l := (p₂.endAt d).2
  have u := (p₁.endAt (h₀.loan_ok s)).2
  have a : z.link (x.link j) = z.link k := l.trans (p₂.ext.merge _ _ u).symm
  have b : z.link (x.link j) < x.link j := a.trans_lt ((m.all k).trans_lt (h₀.before s))
  have r : (z.join (x.link i) (z.link (x.link j))).link (x.link j) =
      z.link (x.link j) := by simp [join,absorb,q.ne]
  have h : ∀ l ∈ x.lead, l ≠ x.link i → x.ink l = x.ink (x.link i) → z.link l = l := by
    intro l p q' a
    have v := c.keep l p q' a
    rw [lead_join t n q] at v
    exact (m.2.leaders_iff.mp (mem_erase.mp v).2).2
  refine ⟨fun w => b.ne (h _ h₀.leader₂ h₀.order.ne w),?_⟩
  intro v₀
  have p := (h₀.loan_ext s).sub (h₀.good.1.via (h₀.touch s))
  have w := h₀.loan_loss s v.1.1 (d.2.self_mem (p₁.ext.sub p))
  have e₀ := (d.all k).trans_lt ((h₀.before s).trans h₀.order)
  have z₀ := h _ w e₀.ne v₀
  have g : z.link (x.link j) = y.link k :=
    a.trans ((p₂.ext.merge _ _ (d.2.fixed _ (p₁.ext.sub p))).symm.trans z₀)
  exact b.ne (r.symm.trans (c.steady (by rw [r,g]; exact v₀)))

theorem Appeal.loan_zero : r = 0 := by
  by_contra d
  exact (h₀.loan_steady s p₁ v p₂ c).1 (h₀.colored s d).symm

theorem Appeal.loan_other :
    (x.loan i j k r Z).ink (x.link k) = (x.loan i j k r Z).ink x.free →
    x.link k ∉ y.lead := by
  intro t w
  obtain ⟨d,_,_,_⟩ := h₀.loan_next s p₁
  have p := (h₀.loan_ext s).sub (h₀.good.1.via (h₀.touch s))
  have u : y.link k = x.link k :=
    (p₁.ext.merge _ _ (h₀.good.2.fixed _ (h₀.good.1.via (h₀.touch s)))).symm.trans
      (d.2.leaders_iff.mp w).2
  apply (h₀.loan_steady s p₁ v p₂ c).2
  have m := h₀.good.2.mem _ (h₀.good.1.via (h₀.touch s))
  rw [(h₀.loan_ext s).mono _ m] at t
  rw [u]
  simpa [loan,draft,shrink,tag] using t

end Sheet
end Symbol
end NR15.Root.Flag
