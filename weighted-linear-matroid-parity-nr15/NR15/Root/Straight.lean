import NR15.Root.StraightNext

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

variable (s : Loud X x.cols (hi X x i j) (lo x j) k x.live Z L)
  (p₁ : Call X (x.shrink Z) k (x.link j) k y M)
  (p₂ : Call X y (x.link i) (x.link j) k z H₀)
include s p₁ p₂

theorem Appeal.straight_effect :
    Effect X x i j z (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  have e := (shrink_ext w.sub).trans (p₁.ext.trans p₂.ext)
  refine ⟨⟨e,p₂.page⟩,?_⟩
  intro R V Y N A u f g b
  have t := e.fits f
  have m := e.sub.trans u
  exact g.straight b (m h₀.src) (m h₀.dst) (t.replay h₀.good h₀.src h₀.left)
    (t.replay h₀.good h₀.dst h₀.right) (e.merge.coarsens _)
    (s.cast (t.copy h₀.good) (t.trim h₀.good h₀.late _ _) (t.agree h₀.good h₀.early))
    (p₁.line _ _ _ _ _ (p₂.ext.sub.trans u) (p₂.ext.fits f) g)
    (p₂.line _ _ _ _ _ u f)

theorem Appeal.straight (t : k < n) :
    Call X x i j n z (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,a,l,_⟩ := h₀.straight_next s p₁
  obtain ⟨_,_,_,q,_⟩ := h₀.straight_start s
  obtain ⟨_,_,_,_,w⟩ := s.log
  have q₁ : x.link k < n := (h₀.good.all k).trans_lt t
  have q₂ : y.link (x.link j) < x.link i := l.trans_lt q
  refine ⟨h₀.straight_effect s p₁ p₂,?_,?_,?_,?_,?_⟩
  · intro c m v r d e
    have m' := p₁.ext.sub m
    have b : y.link c = c :=
      p₁.stop _ m v (t.le.trans r) (q₁.trans_le r).ne'
        (by change c ≠ x.link (x.link j); rwa [h₀.rightmost.fixed])
    exact p₂.stop _ m' b (t.le.trans r) (by rwa [a]) (l.trans_lt (t.trans_le r)).ne'
  · rw [length_raise,fork_length]
    have v : y.potential + M.length ≤ x.lead.card + Z.card := p₁.budget
    have g := p₂.budget
    have h := w.card
    unfold potential at v g ⊢
    omega
  · have v : y.lead.card + (y.free-x.free) + 1 ≤ x.lead.card := p₁.labels
    have g := p₂.labels
    omega
  · have u : y.account + y.lights M + _ ≤ x.account := p₁.paid
    have v := p₂.paid
    rw [a,max_eq_left q₂.le,p₁.ext.black h₀.late] at v
    have e : (x.shrink Z).black (x.link i) = x.black (x.link i) := rfl
    rw [e] at v
    rw [lights_raise,fork_lights,sweep_lights w,p₂.ext.lights p₁.declared,max_eq_left h₀.order.le]
    omega
  exact ((sweepKnown w z.named).append
    (((p₁.declared.sup p₂.ext.sub).raise {k}).append p₂.declared)).raise _

end Sheet
end Symbol
end NR15.Root.Flag
