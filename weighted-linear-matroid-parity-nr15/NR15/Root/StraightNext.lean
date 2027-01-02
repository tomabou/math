import NR15.Root.LeafAim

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
include s

theorem Appeal.straight_start :
    Good X (x.shrink Z) ∧ k ∈ x.named ∧ x.link k ≠ x.link j ∧
    k < x.link i ∧ Below X x.cols x.link (x.link k) (x.link j) k ∧
    Below X x.cols x.link (x.link j) (x.link k) k := by
  have h := s.aim.touched s.present
  obtain ⟨q,p,_⟩ := h₀.older h (.inl s.aim.top.2.1)
  obtain ⟨_,_,_,_,w⟩ := s.log
  have b (l) (m : l ∈ X) (d : k ≤ l) : x.cols (x.link j) l = 0 :=
    s.aim.zero _ (mem_insert_of_mem m) d
  have a (l) (m : l ∈ X) (d : k ≤ l) : x.cols (x.link k) l = 0 :=
    h₀.good.1.upper _ (h₀.good.2.mem _ (h₀.good.1.via h)) _ m ((h₀.good.all k).trans d)
  exact ⟨h₀.good.shrink w.sub,h₀.good.1.via h,p,q,from_left a b,from_left b a⟩

variable (p₁ : Call X (x.shrink Z) k (x.link j) k y M)
include p₁

theorem Appeal.straight_next :
    Good X y ∧ y.link (x.link i) = x.link i ∧ y.link (x.link j) ≤ k ∧
    Below X y.cols y.link (x.link i) (y.link (x.link j)) k := by
  obtain ⟨u,m,p,q,a,b⟩ := h₀.straight_start s
  obtain ⟨v,w⟩ := p₁.endAt u
  have e := h₀.rightmost.fixed
  have t : x.link i ≠ x.link k := (lt_of_le_of_lt (h₀.good.all k) q).ne'
  have h : y.link (x.link i) = x.link i := p₁.stop _ h₀.late h₀.leftmost.fixed q.le
    t (by change x.link i ≠ x.link (x.link j); rw [e]; exact h₀.order.ne')
  have l : y.link (x.link j) ≤ k := w ▸ v.all k
  refine ⟨v,h,l,?_⟩
  have d (j) (t : j ∈ x.named) : y.cols j = x.cols j := p₁.ext.values _ t
  have o : Ends (normal X) (trim X x.link y.cols (x.link i) (x.link j)) (y.cols (x.link j)) k := by
    intro i' m' h'
    rw [trim,d _ h₀.late,d _ h₀.early]
    exact ⟨s.aim.top.2.2 _ m' h',s.aim.zero _ m' h'.le⟩
  have t := p₁.ext.sub h₀.early
  exact lower o p₁.ext.merge w (v.2.fixed _ t) (v.1.upper _ (v.2.mem _ t)) l

end Sheet
end Symbol
end NR15.Root.Flag
