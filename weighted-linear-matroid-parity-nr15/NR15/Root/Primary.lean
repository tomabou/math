import NR15.Root.Shield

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

structure Clear (x y : Sheet F) (a b : ℕ) : Prop where
  keep : ∀ k ∈ x.lead, k ≠ a → x.ink k = x.ink a → k ∈ y.lead
  steady : x.ink (y.link b) = x.ink a → y.link b = b

structure Alone (x : Sheet F) (a : ℕ) (θ : ℕ → F) : Prop where
  dedicated : ∀ i ∈ x.live, θ i = 0
  solo : ∀ i ∈ x.lead, i ≠ a → θ i = 0

def Correction (x y : Sheet F) (a b : ℕ) (t : Tag F) (Q : Log F) :=
  ∃ r : F, (∀ θ : ℕ → F, Listens x y θ → route θ t = θ a - r * θ b) ∧
    (r ≠ 0 → x.ink b = x.ink a ∧ b ∈ y.lead ∧ Q = [])

def Pulse (x y : Sheet F) (a b : ℕ) (L : Log F) :=
  ∃ P v Q, L = P ++ v :: Q ∧
    (∀ θ : ℕ → F, Listens x y θ → Alone x a θ →
      Stops θ P ∧ route θ v.1 = θ a ∧ Stops θ Q) ∧
    (Clear x y a b → Correction x y a b v.1 Q)

def Single (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  Shield X x i j y L ∧
    Pulse x y (max (x.link i) (x.link j)) (min (x.link i) (x.link j)) L

theorem Pulse.raise (t : Pulse x y a₀ b₀ L) (P : Finset ℕ) :
    Pulse x y a₀ b₀ (raises P L) := by
  obtain ⟨B,v,Q,rfl,u,p⟩ := t
  refine ⟨raises P B,(v.1,v.2 ∪ P),raises P Q,by simp [raises],?_,?_⟩
  · intro θ s h
    obtain ⟨r,e,l⟩ := u θ s h
    exact ⟨r.raise P,e,l.raise P⟩
  intro c
  obtain ⟨r,w,t⟩ := p c
  exact ⟨r,w,fun d => ⟨(t d).1,(t d).2.1,by simp [raises,(t d).2.2]⟩⟩

theorem Pulse.prefix (t : Pulse x y a₀ b₀ L)
    (b : ∀ θ, Listens x y θ → Alone x a₀ θ → Stops θ M) :
    Pulse x y a₀ b₀ (M ++ L) := by
  obtain ⟨B,v,Q,rfl,u,p⟩ := t
  refine ⟨M ++ B,v,Q,(List.append_assoc ..).symm,?_,p⟩
  intro θ s h
  obtain ⟨r,e,l⟩ := u θ s h
  exact ⟨(b θ s h).add r,e,l⟩

theorem Single.pulse (v : Single X x i j y L) (t : x.link j < x.link i) :
    Pulse x y (x.link i) (x.link j) L := by
  have m := v.2; rwa [max_eq_left t.le,min_eq_right t.le] at m

theorem Single.swap (v : Single X x i j y L) : Single X x j i y L :=
  ⟨(shield X).swap v.1,by rw [max_comm,min_comm]; exact v.2⟩

variable (h₀ : Appeal X x i j P Q)
include h₀

theorem Appeal.leaf_single (s : Silent X x.cols (lo x j) (residue X x i j r)
    (x.tag i j r) x.live Z L) :
    Single X x i j (x.mergeAt i j Z) (raises (Q ∪ P) L) := by
  refine ⟨(shield _).leaf h₀ s,?_⟩
  rw [max_eq_left h₀.order.le,min_eq_right h₀.order.le]
  apply Pulse.raise
  obtain ⟨U,M,_,w,rfl⟩ := s.log
  refine ⟨M,(x.tag i j r,shell U),[],rfl,?_,?_⟩
  · intro θ _ q
    have t := q.solo _ h₀.leader₂ h₀.order.ne
    exact ⟨Stops.sweep w q.dedicated,by simp [route,tag,t],by simp [Stops]⟩
  intro h
  refine ⟨r,fun _ _ => rfl,?_⟩
  intro d
  obtain ⟨k,t,u,v⟩ := (h₀.from_silent s).same d
  have a := (h₀.good.1.match_ _ h₀.early k t v).trans
    (h₀.good.1.match_ _ h₀.late k t u).symm
  exact ⟨a,h.keep _ h₀.leader₂ h₀.order.ne a,rfl⟩

end Sheet
end Symbol
end NR15.Root.Flag
