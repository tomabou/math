import NR15.Root.Refund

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

theorem Known.drop (t : Known N (L ++ e::M)) : Known N (L++M) :=
  fun _ m => t _ ((List.mem_append.mp m).elim (List.mem_append_left _)
    (fun h => List.mem_append_right _ (.tail _ h)))

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
  (p₁ : Call X (x.shrink Z) k (x.link j) k y M)
  (v : Single X (x.shrink Z) k (x.link j) y M)
include s p₁ v

variable (p₂ : Call X y (x.link i) (x.link j) k z H₀)
  (w : Single X y (x.link i) (x.link j) z H₀)
include p₂ w

omit w in
theorem Appeal.straight_refund
    (u : Refund y z (max (y.link (x.link i)) (y.link (x.link j))) H₀) :
    Refund x z (x.link i) (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,_,_,_,b⟩ := s.log
  have f := (shrink_ext b.sub).trans p₁.ext
  obtain ⟨_,t,m,_⟩ := h₀.straight_next s p₁
  have q := m.trans_lt (h₀.straight_start s).2.2.2.1
  rw [t,max_eq_left q.le] at u
  apply Refund.raise
  apply Refund.sweep _ b (Subset.refl _)
  obtain ⟨A,e,B,rfl,h,p⟩ := u
  refine ⟨raises {k} M ++ A,e,B,(List.append_assoc ..).symm,?_,?_⟩
  · intro θ r u
    have v₀ := v.1.2 k (h₀.straight_early s) θ (h₀.forward_quiet s u) (r.prefix p₂.ext)
    obtain ⟨g,m,q⟩ := h θ (r.suffix f) (h₀.forward_alone s p₁ v u)
    exact ⟨(v₀.raise _).add g,m,q⟩
  rw [List.append_assoc,lights_append,lights_raise,p₂.ext.lights p₁.declared]
  rw [f.black h₀.late] at p
  have t : y.account + y.lights M + _ ≤ x.account := p₁.paid
  omega

end Sheet
end Symbol
end NR15.Root.Flag
