import NR15.Root.Roster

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

def Erases (x : Sheet F) (i j : ℕ) (y : Sheet F) (_ : Log F) :=
  y.lead ⊆ x.lead.erase (max (x.link i) (x.link j))

theorem Erases.weak (p : Erases x i j y L) : y.lead ⊆ x.lead :=
  p.trans (erase_subset ..)

theorem erases (X : Finset ℕ) : Induction X (Erases (F:=F)) := by
  constructor
  · intro x y i j L p; unfold Erases at *; rwa [max_comm]
  · intro x i j P Q r Z L a s
    unfold Erases mergeAt
    rw [max_eq_left a.order.le,
      lead_join (x:=x.shrink Z) a.leader₁ a.leader₂ a.order]
    exact Subset.refl _
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w
    obtain ⟨_,h,l,_⟩ := a.straight_next s p₁
    have n := (a.straight_start s).2.2.2.1
    unfold Erases at w ⊢
    rw [h,max_eq_left (l.trans n.le)] at w
    rw [max_eq_left a.order.le]
    exact w.trans (erase_subset_erase _ v.weak)
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w
  obtain ⟨_,_,q,m,n⟩ := a.loan_pair s p₁ p₂
  have t : (x.loan i j k r Z).link x.free = x.free := a.good.1.untouched _ a.good.1.new
  obtain ⟨_,_,u,_⟩ := a.loan_start s
  obtain ⟨_,_,_,_,b⟩ := s.log
  have l : (x.loan i j k r Z).lead = insert x.free x.lead :=
    (a.good.shrink b.sub).1.draft_lead .. 
  unfold Erases at v ⊢
  rw [t,max_eq_right (show (x.loan i j k r Z).link k ≤ x.free from u.le),
    l,erase_insert a.good.unused] at v
  rw [lead_join m n q,max_eq_left a.order.le]
  exact erase_subset_erase _ (w.weak.trans v)

def Listens (x y : Sheet F) (θ : ℕ → F) :=
  ∀ i ∈ y.named, i ∉ x.named → θ i = route θ (y.expression i)

theorem Listens.suffix (p : Listens x z θ) (e : Extends x y) : Listens y z θ :=
  fun i u v => p i u (fun h => v (e.sub h))
theorem Listens.prefix (p : Listens x z θ) (e : Extends y z) : Listens x y θ := by
  intro i u v
  rw [← e.tagged _ u]
  exact p i (e.sub u) v

def Stops (θ : ℕ → F) (L : Log F) := ∀ e ∈ L, route θ e.1 = 0
theorem Stops.add (h : Stops θ L) (u : Stops θ M) : Stops θ (L++M) :=
  fun _ m => (List.mem_append.mp m).elim (h _) (u _)
theorem Stops.raise (h : Stops θ L) (P : Finset ℕ) : Stops θ (raises P L) := by
  intro e m
  obtain ⟨v,b,rfl⟩ := List.mem_map.mp m
  exact h v b

theorem Stops.sweep (w : Sweep F p out Z Z' L) (t : ∀ l ∈ Z, θ l = 0) :
    Stops θ L := by
  induction w with
  | stop => simp [Stops]
  | fire m _ _ _ ih =>
    intro e q
    rcases List.mem_cons.mp q with rfl|d
    · simp [route,direct,t _ m]
    exact ih (fun _ h => t _ ((erase_subset ..) h)) _ d

end Sheet
end Symbol
end NR15.Root.Flag
