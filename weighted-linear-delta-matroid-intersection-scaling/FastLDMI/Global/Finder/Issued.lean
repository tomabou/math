import FastLDMI.Global.Finder.ReleasedCost

/-! # From a published circuit to the credit for its physical stage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}


open Pressure
variable {W A₀ : Type} [Fintype W] {ι : V → W} {a : ℤ}
    {y : V} {δ ε : Wave W} {g : A₀ → ℕ} {o : A₀} {e : A₀ → Test W}

def Takes (δ : Wave W) (ι : V → W) (q : V → ℤ) (s : Slots V) (h y : V) :=
  ∀ L i, s.hub i = h → δ.value L (ι i) = score L q s.height i h y

def Gives (ε : Wave W) (ι : V → W) (r : V → ℤ) (height : V → ℕ) (k j : V) :=
  ∀ L i, ε.value L (ι i) = score L r height i k j

def Charges (t : Test W) (ι : V → W) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) :=
  ∀ x, t.same x → ∃ i, x = ι i ∧ i ∉ m.special ∧
    ∀ L, t.hit L x → touch m s q a l L i

theorem first (t : Charges (e o) ι s q a l m)
    (out : Gives ε ι r m.height k j) : Advance e g (Pressure.blank W) o ε := by
  classical
  intro L x v
  obtain ⟨i,rfl,_,_⟩ := t x v
  rw [out]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right ..)
  change 0+record e L (ι i) o ≤ _
  apply le_trans _ (score_pos ..)
  unfold record; split <;> omega

theorem issue (z : Problem s B f h q a) (p : Heavy.Issued k s B f h q a u m γ)
    (w : Flow k s B f h q a u m) (pos : 0 < l)
    {J : Finset V} (r₀ : Witness s B f q u m j J)
    (b : j ≠ k) (c : y ∈ J) (d : s.hub y = h)
    (t : Charges (e o) ι s q a l m) (inp : Takes δ ι q s h y)
    (out : Gives ε ι (grow m.price k l) m.height k j)
    (paid : J.card - 1 ≤ g o) :
    Advance e g δ o ε := by
  classical
  intro L x v
  obtain ⟨i,rfl,n,r'⟩ := t x v
  obtain ⟨_,_,t⟩ := p.compact
  have he : s.hub i = h := by_contra fun y => n (t.outside i y)
  rw [out,inp _ i he]
  by_cases cheap : J.card - 1 < L
  · apply le_trans _ (Nat.le_add_right ..)
    apply Nat.mul_le_mul_left
    obtain ⟨p,q⟩ := progress z p w pos n r₀ b c d cheap
    rw [record]; split
    · exact q (r' L (by assumption))
    exact p
  have s₀ := score_le L q s.height i h y
  have r₀ : record e L (ι i) o ≤ 1 := by unfold record;split <;> omega
  refine le_trans (Nat.mul_le_mul (show L ≤ g o by omega) (show _ ≤ 12 by omega)) ?_
  rw [mul_comm]
  exact Nat.le_add_left ..

end Shadow

end
end FastLDMI.Global.Finder
