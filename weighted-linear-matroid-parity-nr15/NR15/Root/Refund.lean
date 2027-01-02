import NR15.Root.Honors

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

def Refund (x y : Sheet F) (a : ℕ) (L : Log F) :=
  ∃ P v Q, L = P ++ v :: Q ∧
    (∀ θ : ℕ → F, Listens x y θ → Alone x a θ →
      Stops θ P ∧ route θ v.1 = θ a ∧ Stops θ Q) ∧
    y.account + y.lights (P++Q) + 2 * x.black a ≤ x.account

def Savings (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  Details X x i j y L ∧ Refund x y (max (x.link i) (x.link j)) L

theorem Refund.raise (h : Refund x y k L) (P : Finset ℕ) : Refund x y k (raises P L) := by
  obtain ⟨B,v,Q,rfl,u,p⟩ := h
  refine ⟨raises P B,(v.1,v.2 ∪ P),raises P Q,by simp [raises],?_,?_⟩
  · intro θ s h
    obtain ⟨r,e,l⟩ := u θ s h
    exact ⟨r.raise P,e,l.raise P⟩
  rw [lights_append,lights_raise,lights_raise,← lights_append]
  exact p

theorem Refund.sweep (h : Refund x y k L) (b : Sweep F p out Z Z' M)
    (u : Z ⊆ x.live) : Refund x y k (M++L) := by
  obtain ⟨B,v,Q,rfl,w,t⟩ := h
  refine ⟨M ++ B,v,Q,(List.append_assoc ..).symm,?_,?_⟩
  · intro θ s h
    obtain ⟨r,e,l⟩ := w θ s h
    exact ⟨(Stops.sweep b (fun _ m => h.dedicated _ (u m))).add r,e,l⟩
  rw [List.append_assoc,lights_append,sweep_lights b,zero_add]
  exact t

variable (h₀ : Appeal X x i j P Q)
include h₀

theorem Appeal.leaf_refund (s : Silent X x.cols (lo x j) (residue X x i j r)
    (x.tag i j r) x.live Z L) :
    Refund x (x.mergeAt i j Z) (x.link i) (raises (Q ∪ P) L) := by
  obtain ⟨U,M,_,w,rfl⟩ := s.log
  apply Refund.raise
  apply Refund.sweep _ w (Subset.refl _)
  refine ⟨[],(x.tag i j r,shell U),[],rfl,?_,?_⟩
  · intro θ _ q
    have t := q.solo _ h₀.leader₂ h₀.order.ne
    exact ⟨by simp [Stops],by simp [route,tag,t],by simp [Stops]⟩
  exact (account_join (x:=x.shrink Z) h₀.leader₁ h₀.leader₂ h₀.order).le

end Sheet
end Symbol
end NR15.Root.Flag
