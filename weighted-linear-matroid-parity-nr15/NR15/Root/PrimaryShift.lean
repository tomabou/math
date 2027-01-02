import NR15.Root.PrimaryClear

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

theorem Appeal.shift_single (u : Grows X (x.loan i j k r Z) y) :
    Single X x i j (z.join (x.link i) (z.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  refine ⟨(shield X).shift h₀ s p₁ v.1 p₂ w.1,?_⟩
  rw [max_eq_left h₀.order.le,min_eq_right h₀.order.le]
  obtain ⟨_,_,_,_,g⟩ := s.log
  have b : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  have d := v.swap.pulse (by rw [b]; exact (h₀.loan_start s).2.2.1)
  rw [b,show (x.loan i j k r Z).link k = x.link k by rfl] at d
  apply Pulse.raise
  unfold forkLog
  apply Pulse.prefix _ (fun _ _ u => Stops.sweep g u.dedicated)
  obtain ⟨A,a,B,e,t,j'⟩ := d
  refine ⟨raises {k} A,(a.1,a.2 ∪ {k}),raises {k} B ++ H₀,
    by simp [raises,e],?_,?_⟩
  · intro θ m h
    have r₀ : Listens x z θ := m
    have r₁ := r₀.prefix p₂.ext
    obtain ⟨m₁,m₂,m₃⟩ := h₀.loan_primary s v e u r₁ h t (r₁.prefix p₁.ext)
    exact ⟨m₁.raise _,m₂,(m₃.raise _).add (h₀.loan_later s p₁ v p₂ w h r₀)⟩
  intro c
  exact h₀.loan_correct s p₁ v p₂ c w j' _

end Sheet
end Symbol
end NR15.Root.Flag
