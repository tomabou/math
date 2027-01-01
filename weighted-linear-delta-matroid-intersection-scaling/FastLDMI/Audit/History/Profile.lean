import FastLDMI.Polar.Transport
import FastLDMI.Audit.Signed.Motion

/-! # Displacement of a signed price profile

We consider the two signed copies of each price. A change of coordinates
can permute these copies, and such a change alone has zero displacement.
Every occurrence of a permutation or a minimum here is proof-only.
Neither the machine nor the dispatcher gets access to this statistic.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Polar Signed
noncomputable section
variable {V K : Type} {q r s : V → ℤ} {a b c : ℕ}

def Tracks (q r : V → ℤ) (j : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (H V), ∀ i, price r (σ i) ≤ price q i + (j : ℤ)

theorem Tracks.trans (p : Tracks q r a) (u : Tracks r s b) : Tracks q s (a+b) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,e⟩ := u
  refine ⟨f.trans g,fun i => ?_⟩
  rw [Equiv.trans_apply]
  have := h i
  have := e (f i)
  omega

theorem Tracks.box (p : Tracks q r a) (h : Box q b) : Box r ((b+a : ℕ) : ℤ) := by
  obtain ⟨f,t⟩ := p
  have u (i : H V) : price q i ≤ (b : ℤ) := by
    rcases i with i|i
    · exact (abs_le.mp (h i)).2
    exact neg_le.mpr (abs_le.mp (h i)).1
  have k (i : H V) : price r i ≤ (b : ℤ) + a := by
    obtain ⟨i,rfl⟩ := f.surjective i
    exact (t i).trans (add_le_add_left (u i) _)
  intro i
  rw [Nat.cast_add]
  exact abs_le.mpr ⟨neg_le.mp (show -r i ≤ _ from k (inr i)),k (inl i)⟩

variable [Fintype V]

theorem tracked (q r : V → ℤ) : ∃ a, Tracks q r a := by
  let f (i : H V) := (price r i - price q i).toNat
  refine ⟨univ.sup f,Equiv.refl _,fun i => ?_⟩
  have l : (price r i - price q i).toNat ≤ univ.sup f :=
    le_sup (f:=f) (mem_univ i)
  rw [Equiv.refl_apply]
  omega

def jump (q r : V → ℤ) := by
  classical
  exact Nat.find (tracked q r)

theorem jump_spec (q r : V → ℤ) : Tracks q r (jump q r) := by
  classical
  exact Nat.find_spec (tracked q r)

theorem Tracks.bound (h : Tracks q r a) : jump q r ≤ a := by
  classical
  exact Nat.find_min' (tracked q r) h

theorem jump_self (q : V → ℤ) : jump q q = 0 :=
  Nat.eq_zero_of_le_zero (Tracks.bound ⟨Equiv.refl _,fun i => by simp⟩)

theorem triangle (q r s : V → ℤ) : jump q s ≤ jump q r + jump r s :=
  ((jump_spec q r).trans (jump_spec r s)).bound

variable [DecidableEq V] [Field K]

theorem preserves {A : Change V K} (h : Preserves q r A) : jump q r = 0 := by
  obtain ⟨σ,u⟩ := full_term h.inv.unit.ne_zero
  refine Nat.eq_zero_of_le_zero (Tracks.bound ⟨σ,fun i => ?_⟩)
  simpa only [Nat.cast_zero,add_zero] using h.inv.filtered (u i)

end
end FastLDMI.Audit.History
