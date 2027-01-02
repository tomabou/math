import NR15.Root.Primary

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

omit p₁ v in
theorem Appeal.forward_quiet (u : Alone x (x.link i) θ) :
    Quiet (x.shrink Z) k (x.link j) k θ := by
  obtain ⟨_,m,_,a,_,_⟩ := h₀.straight_start s
  obtain ⟨_,_,_,_,g⟩ := s.log
  exact ⟨fun _ t => u.dedicated _ (g.sub t),
    fun _ t w => u.solo _ t (w.trans a).ne,u.solo _ (h₀.good.2.self_mem m)
    ((h₀.good.all _).trans_lt a).ne,by
      change θ (x.link (x.link j)) = 0
      rw [h₀.rightmost.fixed]
      exact u.solo _ h₀.leader₂ h₀.order.ne⟩

theorem Appeal.forward_alone (u : Alone x (x.link i) θ) :
    Alone y (x.link i) θ := by
  obtain ⟨_,_,_,_,g⟩ := s.log
  exact ⟨fun _ m => u.dedicated _ (g.sub (p₁.ext.live m)),
    fun _ m => u.solo _ (v.1.1.weak m)⟩

variable (p₂ : Call X y (x.link i) (x.link j) k z H₀)
include p₂

theorem Appeal.forward_clear (w₀ : Single X y (x.link i) (x.link j) z H₀) (u : Clear x z (x.link i) (x.link j)) :
    Clear y z (x.link i) (y.link (x.link j)) := by
  obtain ⟨d,_,_,_⟩ := h₀.straight_next s p₁
  have q := p₂.result d
  obtain ⟨_,_,_,_,g⟩ := s.log
  have e := (shrink_ext g.sub).trans p₁.ext
  have b : z.link (y.link (x.link j)) = z.link (x.link j) :=
    p₂.ext.merge _ _ (d.2.fixed _ (e.sub h₀.early))
  have m := d.2.mem _ (e.sub h₀.early)
  have t := v.1.1.weak
  constructor
  · intro l a f w
    have c := (h₀.good.2.leaders_iff.mp (t a)).1
    rw [e.mono _ c,e.mono _ h₀.late] at w
    exact u.keep _ (t a) f w
  rw [b]
  intro f
  have a : z.link (x.link j) ∈ x.named := by
    exact (h₀.good.2.leaders_iff.mp (t (w₀.1.1.weak (q.2.self_mem
      ((e.trans p₂.ext).sub h₀.early))))).1
  rw [e.mono _ a,e.mono _ h₀.late] at f
  have o := u.steady f
  have p := b.trans o
  exact o.trans (le_antisymm (p.symm.trans_le (q.all _)) (d.all _))

end Sheet
end Symbol
end NR15.Root.Flag
