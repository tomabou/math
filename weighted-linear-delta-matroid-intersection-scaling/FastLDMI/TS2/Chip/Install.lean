import FastLDMI.TS2.Chip.Combine

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

variable {a : Fin n → V} {z : Layout V K n} {β : Matrix V V K}
    {α : MM.Seed} {δ : MM.Bank} {c C N : ℕ}
open Pulse (vector vector_val vector_time)

/-- The working dimension is the number of non-heavy labels plus
a constant.  Both matrix bounds are uniform over smaller widths. -/
structure Limit (K : Type) [Field K] (α : MM.Seed) (δ : MM.Bank)
    (N c : ℕ) : Prop where
  bank : δ.Good
  fit : ∀ b, 0 < b → b ≤ N → Front.Fit α K b c
  fee : ∀ u b r, u ≤ N → 0 < b → b ≤ N → r ≤ b → Front.expense δ K u b r ≤ c*N*b

variable {get : Read V K}
theorem combine_ok (L : Limit K α δ N c) (a : Fin n → V) (i : V) (r₀ : Sensor B get)
    (v : Dense s h M.get) (z : s.Total B f) (g : s.hub h = h)
    (p : ∀ i, w i ≤ d.len) (x : d.len ≤ N) (y : n ≤ N) (u : M.length+2 ≤ N) :
    let Y := combine d α δ a s h i get f w M
    (∃ R β, Fits s h B f w a Y.val R β ∧ i ∈ Core s h R) ∧ Y.time ≤ (1300+3*c)*N*(M.length+2) := by
  let X := select d α s h i get f w M.get
  obtain ⟨e,k,h₀⟩ := select_val (L.fit _ (by omega) u) d s h i r₀ f p M.get
  change X.val.1 = signature s h M.get B f i at e
  change Good _ _ _ _ _ _ i X.val.2 at k
  have t := finish_time L.bank a M M.get X.val.1 X.val.2
  simp only [combine,bind_val,bind_time,vector_time,vector_val,Pulse.fst,Pulse.snd]
  refine ⟨⟨Front.keys X.val.2,Front.coeff X.val.2 (signature s h M.get B f i),?_,k.pin⟩,?_⟩
  · change Fits _ _ _ _ _ a (finish δ a M M.get X.val.1 X.val.2).val _ _
    rw [e]
    exact finish_val z g v (List.map_get_finRange M).symm k a L.bank
  have l : X.val.2.length ≤ M.length+2 := Front.Choice.bound k
  have r := L.fee n _ _ y (by omega) u l
  have b₁ := Nat.mul_le_mul_right (M.length+2)
    (Nat.mul_le_mul_left (400+c) (show d.len+(M.length+2) ≤ 2*N by omega))
  have b₂ := Nat.mul_le_mul_right (M.length+2) x
  have b₃ : N ≤ N*(M.length+2) := Nat.le_mul_of_pos_right _ (by omega)
  change _+1+(X.time+1+(1+1+1+(1+1+1+(finish δ a M M.get X.val.1 X.val.2).time))) ≤ _
  change X.time ≤ _ at h₀
  linarith

def install (d : Axis V) (α : MM.Seed) (δ : MM.Bank) (a : Fin n → V)
    (s : Slots V) (h i : V) (get : Read V K) (f : V → K) (w : V → ℕ) := do
  let M ← rim d s h
  combine d α δ a s h i get f w M

theorem install_ok (L : Limit K α δ N c) (a : Fin n → V) (i : V) (r₀ : Sensor B get)
    (z : s.Total B f) (g : s.hub h = h) (p : ∀ i, w i ≤ d.len)
    (x : d.len ≤ N) (y : n ≤ N) (u : (Rim s h).card+2 ≤ N) :
    let Y := install d α δ a s h i get f w
    (∃ R β, Fits s h B f w a Y.val R β ∧ i ∈ Core s h R) ∧ Y.time ≤ (1400+3*c)*N*((Rim s h).card+2) := by
  have b := rim_time d s h
  have t := rim_len d s h
  obtain ⟨j,a⟩ := combine_ok L a i r₀ (dense d s h) z g p x y (by rw [t];exact u)
  rw [t] at a
  simp only [install,bind_val,bind_time]
  exact ⟨j,by linarith [Nat.zero_le (N*(Rim s h).card)]⟩

end Chip

end
end FastLDMI.TS2
