import NR53.GroveAscend

/-! The augmented degree sums over all chains with only a logarithmic factor for the selected axes. Other axes are never charged as kernel sites. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}

def mass (w : Grove) := w.live.card + 2*w.count + 1
def breadth (w : Grove) := w.width + 2*w.count + 1

theorem Sound.degree (g : w.Sound) (t : ℕ) :
    (w.piece t).d ≤ (w.shared t).card + 2*(w.piece t).len := by
  let z := w.piece t
  have s : ((range z.size).filter (fun i => z.keys i < 2*z.len)) ⊆
      w.shared t ∪ Ico z.width z.size := by
    intro i a
    obtain ⟨u,k⟩ := mem_filter.mp a
    by_cases b : i < z.width
    · rw [Strip.real_key b] at k
      have p : z.landing i z.len < z.len := by omega
      obtain ⟨r,v,_,h⟩ := (Strip.reached p i z.len).mp le_rfl
      obtain ⟨l,d⟩ := is_slot v
      have e := (g.picked l).2.2.2
      rw [d] at e
      obtain ⟨c,m⟩ := Bool.and_eq_true _ _ |>.mp h
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr b,c⟩,e (mem_filter.mpr ⟨mem_range.mpr b,m⟩)⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt b,mem_range.mp u⟩)
  rw [Strip.d,Strip.order,Seats.before,Seats.low]
  refine (card_le_card s).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Strip.size,Nat.add_sub_cancel_left]

theorem Sound.small (g : w.Sound) (t : ℕ) : (w.piece t).d ≤ w.mass := by
  have a : (w.shared t).card ≤ w.live.card := card_filter_le _ _
  have b : (w.piece t).len ≤ w.count := length_small _ _
  unfold mass
  have := g.degree t
  omega

theorem flat (w : Grove) (t : ℕ) : (w.piece t).size+1 ≤ w.breadth := by
  have b : (w.piece t).len ≤ w.count := length_small _ _
  change w.width+2*(w.piece t).len+1 ≤ w.width+2*w.count+1
  omega

theorem Sound.degrees (g : w.Sound) :
    (∑ t ∈ range w.roots.1, (w.piece t).d) ≤ w.mass * (logFactor w.width+1) := by
  refine (sum_le_sum (fun t _ => g.degree t)).trans ?_
  rw [sum_add_distrib,← mul_sum,mass,add_mul,add_mul]
  have u := g.width_sum
  have a := length_sum w
  nlinarith

theorem loads (w : Grove) :
    (∑ t ∈ range w.roots.1, ((w.piece t).len+1)) ≤ w.mass := by
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range,mass]
  have := roots_le w
  have := length_sum w
  omega

end Grove
end NR53.Nested
