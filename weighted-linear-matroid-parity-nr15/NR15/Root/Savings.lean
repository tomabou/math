import NR15.Root.RefundShift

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

theorem savings (X : Finset ℕ) : Induction X (Savings (F:=F) X) := by
  constructor
  · intro x y i j L p
    exact ⟨(details X).swap p.1,by rw [max_comm]; exact p.2⟩
  · intro x i j P Q r Z L a s
    exact ⟨(details X).leaf a s,by rw [max_eq_left a.order.le]; exact a.leaf_refund s⟩
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w
    refine ⟨(details X).straight a s p₁ v.1 p₂ w.1,?_⟩
    rw [max_eq_left a.order.le]
    exact a.straight_refund s p₁ v.1.1 p₂ w.2
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w
  refine ⟨(details X).shift a s p₁ v.1 p₂ w.1,?_⟩
  rw [max_eq_left a.order.le]
  exact a.shift_refund s p₁ v.1.1 p₂ w.1.1 v.1.grows (a.loan_refund s v.2)

structure Charged (X D : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) : Prop
    extends Advanced X D x i j y L where
  reserve : i ∈ x.named → j ∈ x.named → x.link i ≠ x.link j →
    Refund x y (max (x.link i) (x.link j)) L

theorem charged_test (g : Good X x)
    (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D) :
    ∃ y L, Charged X D x i j y L := by
  by_cases b : i ∈ x.named ∧ j ∈ x.named ∧ x.link i ≠ x.link j
  · obtain ⟨a,d,e⟩ := b
    have t := (savings X (F:=F)).and (sleep X)
    obtain ⟨_,_,p,u,s⟩ := t.both (t.run (ceiling X)) g a d e
      (before_limit _ _ _ _) (before_limit _ _ _ _)
    exact ⟨_,_,⟨.call a d e p u.1,fun k _ _ => s k⟩,fun _ _ _ => u.2⟩
  obtain ⟨_,_,t⟩ := advanced g m v
  exact ⟨_,_,t,fun a d e => False.elim (b ⟨a,d,e⟩)⟩

def dark (θ : ℕ → F) (L : Log F) := L.filter fun v => decide (route θ v.1 = 0)

theorem Stops.dark (t : Stops θ L) : Sheet.dark θ L = L :=
  List.filter_eq_self.mpr fun _ m => decide_eq_true (t _ m)

theorem Refund.bound (h : Refund x y k L)
    (t : Listens x y θ) (p : Alone x k θ) (q : θ k ≠ 0) :
    y.account + y.lights (dark θ L) + 2*x.black k ≤ x.account := by
  obtain ⟨A,e,B,rfl,h,p'⟩ := h
  obtain ⟨m,r,n⟩ := h _ t p
  have u : dark θ (A ++ e::B) = A++B := by
    rw [dark,List.filter_append,List.filter_cons]
    simp only [r,decide_eq_true_eq,ite_eq_right q]
    rw [show List.filter (fun v : Hint F => decide (route θ v.1 = 0)) A = A from m.dark,
      show List.filter (fun v : Hint F => decide (route θ v.1 = 0)) B = B from n.dark]
  rwa [u]

end Sheet
end Symbol
end NR15.Root.Flag
