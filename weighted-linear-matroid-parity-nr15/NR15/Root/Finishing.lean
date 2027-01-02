import NR15.Root.Spot
import NR15.Flag.OrderedFinish
import NR15.Flag.OrderedHit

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

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

variable {A₀ B₀ C₀ : Sequence I F} {u₀ : Note I F}

variable {f₀ : I → F} {D₁ E₁ : Sequence I F} {v₁ : Note I F}

theorem unique_hit (u : A₀ ++ u₀::C₀ = B₀ ++ v₁::D₁)
    (a : Lost (axis F k₀) A₀) (b : Lost (axis F k₀) B₀)
    (m : u₀.1 k₀ ≠ 0) (n : v₁.1 k₀ ≠ 0) :
    A₀ = B₀ ∧ u₀ = v₁ ∧ C₀ = D₁ := by
  induction A₀ generalizing B₀ with
  | nil =>
    cases B₀ with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at u
      exact ⟨rfl,u⟩
    | cons v B =>
      have h := (List.cons.inj u).1
      have q := b _ List.mem_cons_self
      rw [← h,dotProduct_comm,dot_axis] at q
      exact (m q).elim
  | cons v A ih =>
    cases B₀ with
    | nil =>
      have h := (List.cons.inj u).1
      have q := a _ List.mem_cons_self
      rw [h,dotProduct_comm,dot_axis] at q
      exact (n q).elim
    | cons b₀ B =>
      obtain ⟨rfl,h⟩ := List.cons.inj u
      obtain ⟨rfl,t⟩ := ih h (fun _ m => a _ (.tail _ m)) (fun _ m => b _ (.tail _ m))
      exact ⟨rfl,t⟩

theorem Seat.prior (p : Seat v₀ j y z i k₀ A₀ B₀ C₀)
    (e : A₀ ++ (B₀ ++ C₀) = D₁ ++ u₀::E₁)
    (a : Lost (axis F k₀) D₁) (u : u₀.1 k₀ ≠ 0) (v : Lost g₀ D₁) :
    Lost g₀ A₀ := by
  obtain ⟨P,h,Q,rfl,l,w,_⟩ := p
  rw [List.append_assoc,List.cons_append,← List.append_assoc] at e
  obtain ⟨rfl,_⟩ := unique_hit e l a (by rw [w]; exact one_ne_zero) u
  exact lost_prefix v

theorem Seat.finish (p : Seat v₀ j y z i k₀ A₀ B₀ C₀)
    (c : Clear y z j (y.link i))
    (f : Foot K h f₀ (A₀ ++ B₀) k₀) (t : A₀ ++ (B₀ ++ C₀) = D₁ ++ u₀::E₁)
    (m : Lost (axis F k₀) D₁) (n : u₀.1 k₀ ≠ 0)
    (d : u₀.1 ≠ axis F k₀) :
    NR15.Flag.Ordered.TF.Finishes K h f₀ (A₀ ++ (B₀ ++ C₀)) k₀ := by
  obtain ⟨P,v,Q,rfl,l,w,_,r⟩ := p
  rw [List.append_assoc,List.cons_append,← List.append_assoc] at t
  obtain ⟨rfl,rfl,rfl⟩ := unique_hit t l m (by rw [w]; exact one_ne_zero) n
  obtain ⟨r,b,u⟩ := r c
  have a : r ≠ 0 := by intro e; apply d; simpa [e] using b
  obtain ⟨_,_,rfl⟩ := u a
  intro A v' B e a n g m q
  rw [List.append_assoc,List.cons_append,← List.append_assoc] at e
  obtain ⟨rfl,rfl,_⟩ := unique_hit e l a (by rw [w]; exact one_ne_zero) n
  exact f _ (lost_snoc m q)

end Sheet
end Symbol
end NR15.Root.Flag
