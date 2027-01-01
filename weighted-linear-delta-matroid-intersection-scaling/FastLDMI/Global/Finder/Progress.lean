import FastLDMI.Global.Finder.SwitchCost

/-! # A local bound by the number of chosen side branches -/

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

def touch (m : Heavy.Machine V K) (s : Slots V) (q : V → ℤ) (a l : ℤ) (L : ℕ) (i : V) :=
  affected m s q L i ∨ (L = 1 ∧ a ≤ q i ∧ q i ≤ a+2*l)

def score (L : ℕ) (q : V → ℤ) (r : V → ℕ) (i h y : V) :=
  1 + (if L = 1 then charge q i h y else 0) + if r i < r y then 1 else 0

theorem score_le (L : ℕ) (q : V → ℤ) (r : V → ℕ) (i h y : V) :
    score L q r i h y ≤ 11 := by
  unfold score charge
  have := bounded (q h - q i) (q y - q i)
  split_ifs <;> omega

theorem score_pos (L : ℕ) (q : V → ℤ) (r : V → ℕ) (i h y : V) :
    1 ≤ score L q r i h y := by unfold score; omega

variable {a : ℤ} {y : V}
    (z : Problem s B f h q a) (e : Issued k s B f h q a u m γ)
    (w : Flow k s B f h q a u m) (pos : 0 < l)
    (n : i ∉ m.special) {J : Finset V} (r₀ : Witness s B f q u m j J)
    (b : j ≠ k) (c : y ∈ J) (d : s.hub y = h)

include z e r₀ w pos n b c d in
theorem progress (cheap : J.card - 1 < L) :
    let old := score L q s.height i h y
    let new := score L (grow m.price k l) m.height i k j
    old ≤ new ∧ (touch m s q a l L i → old < new) := by
  obtain ⟨x,pass,high,nz,_⟩ := r₀.2
  have o := w.before _ n _ b J r₀.1 x pass high nz _ c d
  have inc := w.cover _ n _ b J r₀.1 x pass high nz _ c d L
  have step : (if L = 1 then charge q i h y else 0) ≤
      if L = 1 then charge (grow m.price k l) i k j else 0 := by
    split
    · subst L; exact (step_charge z e pos n r₀ b c d cheap).1
    exact le_rfl
  have order : (if s.height i < s.height y then 1 else 0) ≤
      if m.height i < m.height j then 1 else (0:ℕ) := by
    split_ifs <;> omega
  simp only [score]
  refine ⟨by omega,fun g => ?_⟩
  have x : (L = 1 ∧ paidBy q h i a l) ∨
      s.height y ≤ s.height i ∧ m.height i < m.height j := by
    rcases g with v|⟨v,h,t⟩
    · rcases inc v cheap with ⟨p,m⟩ | p
      · exact .inl ⟨p,by unfold paidBy;omega⟩
      exact .inr p
    exact .inl ⟨v,.inr ⟨h,t⟩⟩
  rcases x with ⟨rfl,v⟩|⟨v,r⟩
  · have := (step_charge z e pos n r₀ b c d cheap).2 v
    simp only [ite_true]
    omega
  rw [if_neg (not_lt.mpr v),if_pos r]
  omega

end Shadow

end
end FastLDMI.Global.Finder
