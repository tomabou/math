import NR15.Root.Appeal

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

def mergeAt (x : Sheet F) (i j : ℕ) (Z : Finset ℕ) :=
  (x.shrink Z).join (x.link i) (x.link j)

theorem Appeal.leafEffect (s : Silent X x.cols (lo x j) (residue X x i j r)
    (tag x i j r) x.live Z L) :
    Effect X x i j (mergeAt x i j Z) (raises (Q ∪ P) L) := by
  obtain ⟨_,_,_,p,_⟩ := s.log
  have e : Extends x (mergeAt x i j Z) := (shrink_ext p.sub).trans (join_ext ..)
  refine ⟨⟨e,(h₀.good.shrink p.sub).1.join h₀.late⟩,?_⟩
  intro R V Y N A n f g y
  have t := e.fits f
  have m := e.sub.trans n
  exact g.silent y (m h₀.src) (m h₀.dst) h₀.order (t.replay h₀.good h₀.src h₀.left)
    (t.replay h₀.good h₀.dst h₀.right)
    (s.cast (t.copy h₀.good) (t.agree h₀.good h₀.early) (h₀.diff t) (by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        outside (fun h => g.board.one (g.board.left (mem_cell.mp h).1))]
      rfl))

theorem Appeal.leaf (s : Silent X x.cols (lo x j) (residue X x i j r)
    (tag x i j r) x.live Z L) (n : ℕ) :
    Call X x i j n (mergeAt x i j Z) (raises (Q ∪ P) L) := by
  have e := h₀.leafEffect s
  obtain ⟨_,_,_,p,rfl⟩ := s.log
  let y := mergeAt x i j Z
  have q : y.lead.card + 1 = x.lead.card :=
    lead_card (x:=x.shrink Z) h₀.leader₁ h₀.leader₂ h₀.order
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · intro k _ m _ a _
    change absorb x.link _ _ k = k
    simp [absorb,m,a]
  · have l : y.live = Z := rfl
    have t := p.card
    rw [potential,l,potential,length_raise,List.length_append,List.length_singleton]
    unfold y at q
    omega
  · rw [show (x.mergeAt i j Z).free = x.free from rfl,Nat.sub_self,add_zero]; exact q.le
  · have f : y.account + 2 * x.black (x.link i) = x.account :=
      account_join (x:=x.shrink Z) h₀.leader₁ h₀.leader₂ h₀.order
    rw [lights_raise,lights_append,sweep_lights p,lights_single,max_eq_left h₀.order.le]
    have a : y.charged (tag x i j r) ≤ x.black (x.link i) := by
      rw [e.ext.charged (Or.inl (h₀.mark r))]
      by_cases u : r = 0 <;> simp [charged,tag,u]
    unfold y at f a
    simp only
    omega
  exact ((sweepKnown p y.named).append (fun _ t => by
    obtain rfl := List.mem_singleton.mp t
    exact .inl (h₀.mark _))).raise _

end Sheet
end Symbol
end NR15.Root.Flag
