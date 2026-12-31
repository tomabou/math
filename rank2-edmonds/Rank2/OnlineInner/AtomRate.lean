import Rank2.OnlineInner.Center

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Docket
variable {m d k L c a b : ℕ} {A B : Wire}


theorem built_rate {need : Bool} {ε : ℝ} {f : Direct} (hε : 0 < ε)
    (h : Residual f need (Star.exponent need ε)) :
    ∃ S, Rates (built S need f) need (Star.exponent need ε) := by
  obtain ⟨S,c,R,hR⟩ := supply hε
  obtain ⟨b,D,P,hD,hq⟩ := h
  obtain ⟨Q,hQ⟩ := Star.total_bits R P
  obtain ⟨E,hE,he⟩ := budget_center need R hε hD
  refine ⟨S,c+b,E,Q,hE,?_⟩
  intro d m hd
  rw [Nat.add_mul] at hd
  have ht : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hr := Nat.mul_le_mul_left c ht
  obtain ⟨t,hF,ht'⟩ := hR d m (by omega)
  obtain ⟨w,hq',hw⟩ := hq d m (by omega)
  by_cases hm : 0 < m
  · rw [built,dite_eq_left hm,dite_eq_left (show 6 ≤ d from hF.grid)]
    exact ⟨_,reduce_ok hF (Bridge.frames_pos m) ⟨0,hm⟩ hF.grid hq'
      (Q := Q) (fun h => hQ m h d t),he ⟨m,t,w,ht',hw⟩⟩
  · refine ⟨0,?_,by simp; positivity⟩
    intro K _ _ g h z a C b hz hh ha hc hb hl hv hm'
    exact (hm hm').elim

theorem supported {need : Bool} {ε : ℝ} (ht : Theory) (hε : 0 < ε)
    {f : Secondary} (h : Irregular f need (Star.exponent need ε))
    (t : SecondaryRun f c a) : Supported need ε := by
  obtain ⟨S,hs⟩ := residual ht hε h
  obtain ⟨T,hr⟩ := built_rate hε hs
  let e := directRun S need (Guard.wrap f) (by rw [Guard.spec_wrap];exact t)
  rw [Guard.spec_wrap] at e
  let z := builtEC T need (Guard.wrap (direct S need f)) (c:=c+a+2097152) (a:=80)
    (by rw [Guard.spec_wrap];exact e)
  rw [Guard.spec_wrap] at z
  exact ⟨_,_,_,hr,⟨z⟩⟩

end Rank2.OnlineInner
