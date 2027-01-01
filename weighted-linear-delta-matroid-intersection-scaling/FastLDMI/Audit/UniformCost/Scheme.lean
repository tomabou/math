import FastLDMI.Audit.UniformCost.Offers
import FastLDMI.Global.Concrete.Parameters

/-! # A parameter witness with no weighted implementation and no fallback oracle

The proof of existence here precedes any choice of root search or recursive
calls. The witness consists of finite parameters, numerical schedules and
their certificates. Only the projection `params` is passed to the algorithm. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.UniformCost
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
open Global.Finder Global.Spiral Global.Cache.SizePlan

open Global.Concrete (Parameters)
variable {ε : ℝ}

structure Scheme (ε : ℝ) where
  target : 0 < ε
  slack : ℝ
  offer : Offer slack
  degree : ℕ
  positive : 0 < degree
  gap : 2*(slack+exponent degree) < ε
  threshold : ℕ
  large : ∀ n, threshold < n → Large offer.frame.q degree offer.frame.base n
  scale : Scale offer.frame.q (offer.frame.fees threshold) degree

namespace Scheme

def params (s : Scheme ε) : Parameters :=
  ⟨s.degree,s.threshold,s.offer.frame.q.kernels,s.offer.frame.menu,
    s.offer.ordinary,s.offer.tied.kernels⟩

def bound (s : Scheme ε) : ℝ := s.scale.bound ε

theorem bound_pos (s : Scheme ε) : 0 < s.bound := s.scale.bound_pos s.gap

theorem exists_of_pos (h : 0 < ε) : Nonempty (Scheme ε) := by
  let e := min ε Spiral.room
  have p : 0 < e := lt_min h (by unfold Spiral.room; norm_num)
  obtain ⟨D,d,g⟩ := choose_degree p
  obtain ⟨o⟩ := UniformCost.offer (show 0 < e/8 by positivity)
  obtain ⟨B,l⟩ := cutoff o.frame.q d o.frame.base_grows (g.trans_le (min_le_right ..))
  obtain ⟨r,A,y⟩ := o.frame.q.common_ok _ d (o.frame.grows B)
  exact ⟨⟨h,e/8,o,D,d,g.trans_le (min_le_left ..),B,l,⟨r,A,y⟩⟩⟩

theorem applies (s : Scheme ε) (z : Global.Kit)
    (h : z.Valid (s.offer.frame.fees s.threshold)) :
    Fixed (s.offer.frame.q.program s.positive z) ε s.bound :=
  s.scale.applies s.positive s.gap s.target z h

end Scheme

end
end FastLDMI.UniformCost
