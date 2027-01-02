import NR15.Root.PrimaryForward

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

variable (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
  (p₁ : Call X (x.shrink Z) k (x.link j) k y M)
  (v : Single X (x.shrink Z) k (x.link j) y M)
include s p₁ v

variable (p₂ : Call X y (x.link i) (x.link j) k z H₀)
  (w : Single X y (x.link i) (x.link j) z H₀)
include p₂ w

theorem Appeal.forward_correction {H₀' : Log F} (u : Clear x z (x.link i) (x.link j))
    (m : Correction y z (x.link i) (y.link (x.link j)) t H₀') :
    Correction x z (x.link i) (x.link j) t H₀' := by
  obtain ⟨r,d,e⟩ := m
  obtain ⟨a,_,_,_⟩ := h₀.straight_next s p₁
  obtain ⟨_,_,_,_,g⟩ := s.log
  have f := (shrink_ext g.sub).trans p₁.ext
  by_cases b : r = 0
  · exact ⟨r,fun θ m => by rw [d _ (m.suffix f),b]; simp,fun n => False.elim (n b)⟩
  obtain ⟨same,p,o⟩ := e b
  have l := (h₀.good.2.leaders_iff.mp (v.1.1.weak (w.1.1.weak p))).1
  rw [f.mono _ l,f.mono _ h₀.late] at same
  have b' := ((p₂.result a).2.leaders_iff.mp p).2
  have k : z.link (y.link (x.link j)) = z.link (x.link j) :=
    p₂.ext.merge _ _ (a.2.fixed _ (f.sub h₀.early))
  have t := k.symm.trans b'
  have q := u.steady (t.symm ▸ same)
  have r' := t.symm.trans q
  rw [r'] at same p d
  exact ⟨_,fun _ m => d _ (m.suffix f),fun _ => ⟨same,p,o⟩⟩

theorem Appeal.straight_single :
    Single X x i j z (raises (Q ∪ P) (forkLog k L M H₀)) := by
  refine ⟨(shield X).straight h₀ s p₁ v.1 p₂ w.1,?_⟩
  rw [max_eq_left h₀.order.le,min_eq_right h₀.order.le]
  obtain ⟨_,_,_,_,b⟩ := s.log
  have f := (shrink_ext b.sub).trans p₁.ext
  obtain ⟨_,t,m,_⟩ := h₀.straight_next s p₁
  have u := w.pulse (by rw [t]; exact m.trans_lt (h₀.straight_start s).2.2.2.1)
  rw [t] at u
  apply Pulse.raise
  unfold forkLog
  refine Pulse.prefix (Pulse.prefix ?_ ?_) ?_
  · obtain ⟨B,v₀,Q,rfl,l,r⟩ := u
    refine ⟨B,v₀,Q,rfl,?_,?_⟩
    · intro θ m h
      exact l θ (m.suffix f) (h₀.forward_alone s p₁ v h)
    exact fun a => h₀.forward_correction s p₁ v p₂ w a (r (h₀.forward_clear s p₁ v p₂ w a))
  · intro θ m h
    exact (v.1.2 k (h₀.straight_early s) θ (h₀.forward_quiet s h) (m.prefix p₂.ext)).raise _
  intro θ _ u
  exact Stops.sweep b u.dedicated

end Sheet
end Symbol
end NR15.Root.Flag
