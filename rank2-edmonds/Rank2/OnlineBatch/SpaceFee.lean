import Rank2.OnlineBatch.Fuel
import Rank2.OnlineBatch.PanelFee
import Rank2.OnlineBatch.TrialFee
import Rank2.OnlineBatch.MeasureGroup
import Rank2.OnlineBatch.Batches

/-! Size checks for the supplementary tariffs. A list with a product
index is counted together with the input intervals. A disjoint sum
is counted together with the attached subsets used to form it.
These are source-level size bounds, independent of compiler erasure. -/
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
namespace Rank2.Online.Batch.SpaceFee
open Large
variable {m n p r : ℕ} {I J C U : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype U]

/-- Both orientations of the chart, counting the two constituent
intervals of each line header as well as the product. -/
theorem ambient (n p m : ℕ) :
    64 * (2*(n+p) + 8*(m+2+Fintype.card (Line m))) ≤
      headers (FactoryEC.roundHeaders n p m) := by
  rw [line_card,headers,FactoryEC.roundHeaders]
  omega

/-- In a trial, r^739 indexes the consecutive batches and r^16 the
history tape. The row keys use a product of the two displayed ranges.
The original and restricted color lists are bounded by the same label
count. We include the constituents even if the product is shared. -/
theorem trial (hr : 0<r) (hc : Fintype.card C ≤ 3*r^16+2) (m : ℕ) :
    64 * (r^739 + r^16 + r^2560 + r^320 + Fintype.card (Keys.Short r) +
      4*Fintype.card C + 2*(m+2+Fintype.card (Line m))) ≤
    headers (64*(Numbered.size (Keys.Short r)+2*m+1)) := by
  rw [Numbered.size_card,Keys.size,line_card,headers]
  have h₁ := Nat.pow_le_pow_right hr (show 739 ≤ 2880 by decide)
  have h₂ := Nat.pow_le_pow_right hr (show 16 ≤ 2880 by decide)
  have h₃ := Nat.pow_le_pow_right hr (show 2560 ≤ 2880 by decide)
  have h₄ := Nat.pow_le_pow_right hr (show 320 ≤ 2880 by decide)
  omega

/-- A packed screen includes a copy of each factor, each intermediate
product or sum, and the final concatenated row type. -/
theorem packed (hu : 0<Fintype.card U) (hi : Fintype.card I ≤ 4*width m) :
    64 * (m+2+Fintype.card (Line m)+Fintype.card (I ⊕ Line m)+
      Fintype.card (AddrSet (Line m) I)+Fintype.card C+Fintype.card U+
      Fintype.card (C × Bool)+Fintype.card ((C × Bool) × U)+
      Fintype.card (Measure.Width C U)) ≤ headers (panelHeaders m C U) := by
  unfold panelHeaders headers AddrSet Measure.Width
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Line,
    Fintype.card_fin,Nat.add_mul,one_mul,Nat.mul_comm 2 (Fintype.card C)]
  have h : Fintype.card C*2 ≤ Fintype.card C*2*Fintype.card U :=
    Nat.le_mul_of_pos_right _ hu
  unfold width at hi
  omega

/-- Measure the local group, form its line interval, recover the
cardinality at the tester, and allow another copy of both headers. -/
theorem localGroup (G : Finset (Fin m)) :
    (measure G).work + 32*(2*(G.card+2+Fintype.card (Line G.card))+G.card) ≤
      (sized G none).work := by
  simp only [sized_eq,measure_eq,Run.step,Option.getD,line_card]
  omega

theorem auxiliary (hi : Fintype.card J ≤ 4*width m)
    (D : Finset (Line m)) (E : Finset J) :
    32 * (m+2+Fintype.card (Line m)+Fintype.card D+Fintype.card E+
      Fintype.card (D ⊕ E)) ≤ 896*(m+1) := by
  have hd := D.card_le_univ
  have he := E.card_le_univ
  rw [line_card] at hd
  unfold width at hi
  simp only [Fintype.card_sum,Fintype.card_coe,line_card]
  omega

theorem request (hi : Fintype.card J ≤ 4*width m) (test : Fin m → Bool)
    (D : Finset (Line m)) (E : Finset J) :
    (region test m le_rfl).work + 16 +
      32 * (m+2+Fintype.card (Line m)+Fintype.card D+Fintype.card E+
        Fintype.card (D ⊕ E)) ≤ (sectionRun test).work :=
  Nat.add_le_add_left (auxiliary hi D E) _

theorem replay (hi : Fintype.card J ≤ 4*width m) (G : Finset (Fin m))
    (D : Finset (Line m)) (E : Finset J) :
    (measure G).work +
      32 * (m+2+Fintype.card (Line m)+Fintype.card D+Fintype.card E+
        Fintype.card (D ⊕ E)) ≤ (sized G (some m)).work :=
  Nat.add_le_add_left (auxiliary hi D E) _

end Rank2.Online.Batch.SpaceFee
