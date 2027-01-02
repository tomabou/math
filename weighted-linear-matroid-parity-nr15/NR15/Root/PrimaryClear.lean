import NR15.Root.PrimaryTint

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

theorem Appeal.loan_clear (w : Single X y (x.link j) x.free z H₀) :
    Clear (x.loan i j k r Z) y x.free (x.link k) := by
  obtain ⟨d,_,_,_⟩ := h₀.loan_next s p₁
  obtain ⟨m,_,q,t,n⟩ := h₀.loan_pair s p₁ p₂
  have y₀ : (x.loan i j k r Z).ink x.free = x.ink (x.link i) := by
    simp [loan,draft,shrink,tag]
  have e := h₀.loan_ext s
  have g := h₀.good.1.via (h₀.touch s)
  constructor
  · intro l b u z₀
    obtain ⟨_,_,_,_,b₀⟩ := s.log
    have r₀ : (x.loan i j k r Z).lead = insert x.free x.lead :=
      (h₀.good.shrink b₀.sub).1.draft_lead ..
    rw [r₀] at b
    have l₀ := (mem_insert.mp b).resolve_left u
    by_cases a : l = x.link i
    · exact a.symm ▸ w.1.1.weak t
    rw [e.mono _ (h₀.good.2.leaders_iff.mp l₀).1,y₀] at z₀
    have v := c.keep l l₀ a z₀
    rw [lead_join t n q] at v
    exact w.1.1.weak (mem_erase.mp v).2
  have u : y.link (x.link k) = y.link k :=
    p₁.ext.merge _ _ (h₀.good.2.fixed _ g)
  rw [u]
  intro b
  have f := h₀.loan_loss s v.1.1 (d.2.self_mem (p₁.ext.sub (e.sub g)))
  rw [e.mono _ (h₀.good.2.leaders_iff.mp f).1,y₀] at b
  exact False.elim ((h₀.loan_steady s p₁ v p₂ c).2 b)

theorem Appeal.loan_correct {M' : Log F} (w : Single X y (x.link j) x.free z H₀)
    (h : Clear (x.loan i j k r Z) y x.free (x.link k) →
      Correction (x.loan i j k r Z) y x.free (x.link k) t M') (L' : Log F) :
    Correction x (z.join (x.link i) (z.link (x.link j))) (x.link i) (x.link j) t L' := by
  obtain ⟨a,u,b⟩ := h (h₀.loan_clear s p₁ v p₂ c w)
  have e : a = 0 := by
    by_contra n
    exact h₀.loan_other s p₁ v p₂ c (b n).1 (b n).2.1
  refine ⟨0,?_,fun n => False.elim (n rfl)⟩
  intro θ m
  have r₀ : Listens x z θ := m
  have r₁ := r₀.prefix p₂.ext
  have r₂ := r₁.suffix (h₀.loan_ext s)
  rw [u θ r₂,e,h₀.loan_route s (r₁.prefix p₁.ext),h₀.loan_zero s p₁ v p₂ c]
  simp

end Sheet
end Symbol
end NR15.Root.Flag
