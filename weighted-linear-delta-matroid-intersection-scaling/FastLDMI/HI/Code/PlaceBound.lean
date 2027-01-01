import FastLDMI.HI.Code.Place

/-! # Size of the sorting buffers on a valid mutation -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    (z : Schedule T I R)

local notation "W" => V T I R
local notation "N" => size T I R

theorem placeTime_bound {B C : Board T I R K} {d : ℕ} {X Y : Finset W}
    {c f : W} {p : W → W} (h : Layout B C d X Y c f p) (bound : d < N) :
    placeTime z (B.rank,C.level,d,C.assigned,X,Y,c,f,p) ≤ 25000*N := by
  let x : Placement W := (B.rank,C.level,d,C.assigned,X,Y,c,f,p)
  have pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨c⟩
  have a : ∀ i, tie x i ≤ N := by
    intro i
    change tieKey Y f i ≤ Fintype.card W + 1
    unfold tieKey
    split_ifs <;> omega
  have b : ∀ i, row x i ≤ N := by
    intro i
    change rowKey B.rank p X Y c i ≤ Fintype.card W + 1
    rw [rowKey]
    split
    · omega
    exact (h.small _).le.trans (Nat.le_succ _)
  have e : ∀ i, fresh x i ≤ N := by
    intro i
    change freshKey X i ≤ Fintype.card W + 1
    unfold freshKey
    split <;> omega
  have g : ∀ i, band x i ≤ N := by
    intro i
    change bandKey d C.assigned C.level i ≤ N
    rw [bandKey]
    split
    · exact (h.capped ‹_›).trans bound.le
    exact bound
  have ia := pass.inj h.old.ranks (tie x)
  have ib := pass.inj ia (row x)
  have ic := pass.inj ib (fresh x)
  have h₁ := sortTime_bound z h.old.ranks h.small a
  have h₂ := sortTime_bound z ia (pass.bounded _ _) b
  have h₃ := sortTime_bound z ib (pass.bounded _ _) e
  have h₄ := sortTime_bound z ic (pass.bounded _ _) g
  change 1000*N + sortTime z B.rank (tie x) + sortTime z (pass B.rank (tie x)) (row x) +
    sortTime z (pass (pass B.rank (tie x)) (row x)) (fresh x) +
    sortTime z (pass (pass (pass B.rank (tie x)) (row x)) (fresh x)) (band x) ≤ 25000*N
  omega

end FastLDMI.HI.Code
