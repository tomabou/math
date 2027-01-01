import FastLDMI.AxisInventory.Widths
import FastLDMI.ReductionShape

/-! Static slot numbers. A folded sum and a physical range can have equal widths. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

open FastLDMI.Reduction

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 800000

theorem publicWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin n) := by
  apply stored 0
  change Fintype.card (Fin n) = 1*n + 0*x + 0*y + 0
  simp only [Fintype.card_fin]
  omega

theorem privateLeftWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (x+1)) := by
  apply stored 1
  change Fintype.card (Fin (x+1)) = 0*n + 1*x + 0*y + 1
  simp only [Fintype.card_fin]
  omega

theorem privateRightWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (y+1)) := by
  apply stored 2
  change Fintype.card (Fin (y+1)) = 0*n + 0*x + 1*y + 1
  simp only [Fintype.card_fin]
  omega

theorem publicLeftWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin n ⊕ Fin (x+1)) := by
  apply stored 3
  change Fintype.card (Fin n ⊕ Fin (x+1)) = 1*n + 1*x + 0*y + 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem publicRightWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin n ⊕ Fin (y+1)) := by
  apply stored 4
  change Fintype.card (Fin n ⊕ Fin (y+1)) = 1*n + 0*x + 1*y + 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem leftSideWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ ((Fin n ⊕ Fin (x+1)) ⊕ Fin n) := by
  apply stored 5
  change Fintype.card ((Fin n ⊕ Fin (x+1)) ⊕ Fin n) = 2*n + 1*x + 0*y + 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem rightSideWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ ((Fin n ⊕ Fin (y+1)) ⊕ Fin n) := by
  apply stored 6
  change Fintype.card ((Fin n ⊕ Fin (y+1)) ⊕ Fin n) = 2*n + 0*x + 1*y + 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sidesWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (((Fin n ⊕ Fin (x+1)) ⊕ Fin n) ⊕ ((Fin n ⊕ Fin (y+1)) ⊕ Fin n)) := by
  apply stored 7
  change Fintype.card (((Fin n ⊕ Fin (x+1)) ⊕ Fin n) ⊕ ((Fin n ⊕ Fin (y+1)) ⊕ Fin n)) = 4*n + 1*x + 1*y + 2
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem privatePairWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (x+1) ⊕ Fin (y+1)) := by
  apply stored 8
  change Fintype.card (Fin (x+1) ⊕ Fin (y+1)) = 0*n + 1*x + 1*y + 2
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem dummiesWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ ((Fin (x+1) ⊕ Fin (y+1)) ⊕ Fin 1) := by
  apply stored 9
  change Fintype.card ((Fin (x+1) ⊕ Fin (y+1)) ⊕ Fin 1) = 0*n + 1*x + 1*y + 3
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem basisWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ ((((Fin n ⊕ Fin (x+1)) ⊕ Fin n) ⊕ ((Fin n ⊕ Fin (y+1)) ⊕ Fin n)) ⊕ ((Fin (x+1) ⊕ Fin (y+1)) ⊕ Fin 1)) := by
  apply stored 10
  change Fintype.card ((((Fin n ⊕ Fin (x+1)) ⊕ Fin n) ⊕ ((Fin n ⊕ Fin (y+1)) ⊕ Fin n)) ⊕ ((Fin (x+1) ⊕ Fin (y+1)) ⊕ Fin 1)) = 4*n + 2*x + 2*y + 5
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem slotsWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (slots n (x+1) (y+1))) := by
  apply stored 11
  change Fintype.card (Fin (slots n (x+1) (y+1))) = 12*n + 12*x + 12*y + 25
  simp only [Fintype.card_fin, slots]
  omega

theorem bankWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1))) := by
  apply stored 12
  change Fintype.card (Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1))) = 24*n + 24*x + 24*y + 50
  simp only [Fintype.card_sum, Fintype.card_fin, slots]
  omega

theorem auxWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ ((Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1))) ⊕ (Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1)))) := by
  apply stored 13
  change Fintype.card ((Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1))) ⊕ (Fin (slots n (x+1) (y+1)) ⊕ Fin (slots n (x+1) (y+1)))) = 48*n + 48*x + 48*y + 100
  simp only [Fintype.card_sum, Fintype.card_fin, slots]
  omega

theorem verticesWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Vtx n x y) := by
  apply stored 14
  change Fintype.card (Vtx n x y) = 52*n + 50*x + 50*y + 105
  simp only [Physical.vertex_card, Physical.labels]
  omega

theorem pairVerticesWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Vtx n x y ⊕ Vtx n x y) := by
  apply stored 15
  change Fintype.card (Vtx n x y ⊕ Vtx n x y) = 104*n + 100*x + 100*y + 210
  rw [Fintype.card_sum, Physical.vertex_card, Physical.labels]
  omega

theorem labelsWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (Physical.labels n x y)) := by
  apply stored 14
  change Fintype.card (Fin (Physical.labels n x y)) = 52*n + 50*x + 50*y + 105
  simp only [Fintype.card_fin, Physical.labels]
  omega

theorem termsWidth (n x y : ℕ) : Stored ⟨n,x,y⟩ (Fin (Physical.terms n x y)) := by
  apply stored 15
  change Fintype.card (Fin (Physical.terms n x y)) = 104*n + 100*x + 100*y + 210
  simp only [Fintype.card_fin, Physical.terms, Physical.labels]
  omega

end FastLDMI.AxisInventory
