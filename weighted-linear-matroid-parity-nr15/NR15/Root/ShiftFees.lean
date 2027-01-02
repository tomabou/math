import NR15.Root.ShiftEffect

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

theorem Appeal.loan_charge :
    z.account + z.lights M + z.lights H₀ ≤ x.account + x.black (x.link i) := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  obtain ⟨_,a,b,_⟩ := h₀.loan_next s p₁
  have d := h₀.loan_start s
  have e := (h₀.loan_ext s).trans p₁.ext
  have c : x.charged (tag x i j r) ≤ x.black (x.link j) := by
    by_cases g : r = 0
    · simp [charged,tag,g]
    simp [charged,tag,g,black,h₀.colored s g]
  have f := (h₀.good.shrink w.sub).draft_account (x.clip i j k r) (x.tag i j r)
  change (x.loan i j k r Z).account = x.account + 2 * x.black (x.link i)
    + x.charged (x.tag i j r) at f
  have u := p₁.paid
  have v := p₂.paid
  have n : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  have m : (x.loan i j k r Z).black x.free = x.black (x.link i) :=
    draft_black (x.shrink Z) (x.clip i j k r) (x.tag i j r)
  rw [n,show (x.loan i j k r Z).link k = x.link k from rfl,max_eq_right d.2.2.1.le,m,f] at u
  rw [a,max_eq_left (b.trans (h₀.before s).le),e.black h₀.early] at v
  rw [p₂.ext.lights p₁.declared]
  omega

theorem Appeal.shift (t : k < n) :
    Call X x i j n (z.join (x.link i) (z.link (x.link j)))
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  obtain ⟨_,_,_,_,w⟩ := s.log
  obtain ⟨_,_,q,a,b⟩ := h₀.loan_pair s p₁ p₂
  have f : (x.loan i j k r Z).lead.card = x.lead.card + 1 :=
    (h₀.good.shrink w.sub).draft_card (x.clip i j k r) (x.tag i j r)
  have o := lead_card a b q
  refine ⟨h₀.shift_effect s p₁ p₂,?_,?_,?_,?_,?_⟩
  · intro l m v r d e
    simp [join,absorb,h₀.loan_safe' s p₁ p₂ m v (t.trans_le r) e,d]
  · rw [length_raise,fork_length,potential,show (z.join _ _).live = z.live from rfl,potential]
    have d := w.card
    have u := p₁.budget
    have v := p₂.budget
    unfold potential at u v
    rw [f,show (x.loan i j k r Z).live = Z from rfl] at u
    omega
  · have u := p₁.labels
    have v := p₂.labels
    rw [f,show (x.loan i j k r Z).free = x.free+1 from rfl] at u
    rw [show (z.join _ _).free = z.free from rfl]
    omega
  · have m := (h₀.loan_ext s).trans (p₁.ext.trans p₂.ext)
    have l := account_join a b q
    rw [m.black h₀.late] at l
    have v := h₀.loan_charge s p₁ p₂
    rw [lights_raise,fork_lights,sweep_lights w,max_eq_left h₀.order.le]
    change _ + (0 + (z.lights M + z.lights H₀)) + _ ≤ _
    omega
  exact ((sweepKnown w z.named).append
    (((p₁.declared.sup p₂.ext.sub).raise {k}).append p₂.declared)).raise _

end Sheet
end Symbol
end NR15.Root.Flag
