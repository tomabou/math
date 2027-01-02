import NR15.Root.CoordinatesPrefix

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

def Foot (K : Matrix I I F) (h : I → I) (f : I → F)
    (A : Sequence I F) (i : I) :=
  ∀ g, Lost g A → ∀ S, Path.Choice h id S → i ∈ S → ¬Hit K S f g

def Seat (v : ℕ → I → F) (j : ℕ) (y z : Sheet F) (i : ℕ) (k : I)
    (A B C : Sequence I F) :=
  ∃ P u Q, B = P ++ u :: Q ∧ Lost (axis F k) (A ++ P) ∧ u.1 k = 1 ∧
    Lost (axis F k) (Q ++ C) ∧
    (Clear y z j (y.link i) →
      ∃ r : F, u.1 = axis F k - r • v (y.link i) ∧
      (r ≠ 0 → y.ink (y.link i) = y.ink j ∧ y.link i ∈ z.lead ∧ Q = []))

theorem lost_add (p : Lost g₀ A₀) (q : Lost g₀ B₀) : Lost g₀ (A₀++B₀) :=
  fun _ t => (List.mem_append.mp t).elim (p _) (q _)

theorem lost_prefix (p : Lost g₀ (A₀++B₀)) : Lost g₀ A₀ :=
  fun _ t => p _ (List.mem_append_left _ t)

theorem lost_tail (p : Lost g₀ (A₀++B₀)) : Lost g₀ B₀ :=
  fun _ t => p _ (List.mem_append_right _ t)

theorem lost_snoc (p : Lost g₀ (A₀ ++ B₀)) (t : g₀ ⬝ᵥ u₀.1 = 0) :
    Lost g₀ (A₀ ++ (B₀ ++ [u₀])) := by
  rw [← List.append_assoc]
  exact lost_add p (fun _ m => by obtain rfl := List.mem_singleton.mp m; exact t)

variable (p₀ : Event X D x J y L i j z M)
include p₀

theorem Event.seat (a : Course X D z J₂ w H₀) (d : Key v₀ j k₀) (η : ℕ → Finset I) :
    Seat v₀ j y z i k₀ (sequence x y v₀ η L)
      (sequence x w v₀ η (raises {i} M)) (sequence x w v₀ η H₀) := by
  obtain ⟨P,e,Q,h,q,b⟩ := p₀.unit
  let θ := compute x w (profile v₀ k₀)
  have m := (p₀.finish.append a).script.grow
  have u : Listens x w θ := m.listens _
  have t := p₀.issued.signal m d
  obtain ⟨s₀,s₁,s₂,s₃,s₄⟩ := q θ (u.prefix a.ext) t
  let pr := raises {i} P
  let sf := raises {i} Q
  let v := route (compute x w v₀) e.1
  refine ⟨sequence x w v₀ η pr,(v,Net.support η (e.2 ∪ {i})),
    sequence x w v₀ η sf,?_,?_,?_,?_,?_⟩
  · rw [h]
    simp [sequence,pr,sf,raises,v]
  · have g := p₀.prior.stable p₀.issued (p₀.ext.trans a.ext) v₀ η
    rw [← g]
    exact lost_add (paused s₀) (paused (s₁.raise _))
  · change v k₀ = 1
    have j₀ : θ j = 1 := by
      unfold θ
      rw [p₀.issued.start p₀.candidate]
      simp [profile,d.root,axis]
    unfold v
    rw [← pointwise]
    exact s₂.trans j₀
  · have t := a.dead s₄ (u.suffix (p₀.prior.ext.trans p₀.ext))
    exact lost_add (paused (s₃.raise _)) (paused t)
  intro c
  obtain ⟨r,f,g⟩ := p₀.correction a d (b c)
  exact ⟨r,f,fun t => ⟨(g t).1,(g t).2.1,by simp [sf,(g t).2.2,sequence,raises]⟩⟩

end Sheet
end Symbol
end NR15.Root.Flag
