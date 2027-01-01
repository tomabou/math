import WLMI.Distances.HalfRenew

/-! # A bound linear in the number of sites and in the width of the factorization -/
noncomputable section
namespace WLMI.Half
open Conga Near
variable {r n h l k : ℕ}

def logs (h l k : ℕ) := (h+1)*(l+1)*(k+1)^2

theorem covered (hr : 0 < r) :
    r ≤ r*logs h l k ∧ k+1 ≤ r*logs h l k ∧ width r ≤ 1025*(r*logs h l k) := by
  have ha : r ≤ r*logs h l k := Nat.le_mul_of_pos_right _ (by unfold logs; positivity)
  exact ⟨ha,(Nat.le_mul_of_pos_left _ hr).trans' (by unfold logs; ring_nf; omega),
    (width_le hr).trans (Nat.mul_le_mul_left _ ha)⟩

theorem site_time (hr : 0 < r) :
    unitFee (width r+width r) h l ≤ 50000000*(r*logs h l k) := by
  have hd := width_le hr
  unfold unitFee logs
  calc
    _ ≤ 20000*(2051*r)*(h+1)*(l+1) := by gcongr; omega
    _ ≤ _ := by ring_nf; omega

theorem event_time (hr : 0 < r) :
    rate (width r+width r) h l k ≤ 800000000*(r*logs h l k) := by
  have ht := site_time (h := h) (l := l) (k := k) hr
  have ha : 2000*(h+k+1)*(k+1)+2 ≤ 10000*(r*logs h l k) := by
    apply le_trans _ (Nat.mul_le_mul_left 10000 (Nat.le_mul_of_pos_left _ hr))
    unfold logs; ring_nf; omega
  have hb : (k+1)*(k+1)*levelFee (width r+width r) h l ≤
      600000000*(r*logs h l k) := by
    unfold levelFee unitFee logs
    calc
      _ ≤ (k+1)*(k+1)*(12*(20000*(2051*r)*(h+1)*(l+1))) := by
        have := width_le hr
        gcongr; omega
      _ ≤ _ := by ring_nf; omega
  unfold rate base; omega

theorem search_time (hr : 0 < r) (hn : r ≤ n) :
    searchFee n r (width r) h l k ≤ 4000000000*(n*r*logs h l k) := by
  have ht := site_time (h := h) (l := l) (k := k) hr
  have hu := event_time (h := h) (l := l) (k := k) hr
  obtain ⟨ha,hb,hc⟩ := covered (h := h) (l := l) (k := k) hr
  let L := r*logs h l k
  have hp : L ≤ n*L := Nat.le_mul_of_pos_left _ (by omega)
  have hj : stepFee r (width r) h l k ≤ 810000000*L := by
    unfold stepFee readFee L; omega
  have hm : perRow (width r) h l k ≤ 810000000*L := by
    unfold perRow L; omega
  have h₁ : (n+r+1)*stepFee r (width r) h l k ≤ 3*n*(810000000*L) := by gcongr; omega
  have h₂ : r*perRow (width r) h l k ≤ n*(810000000*L) := by gcongr
  have h₃ : (n+r)*(2*unitFee (width r+width r) h l+6) ≤ 2*n*(110000000*L) := by
    unfold L; gcongr <;> omega
  have h₄ : (n+r)*(200+100*width r) ≤ 2*n*(200000*L) := by
    unfold L; gcongr <;> omega
  have hh : n*r*logs h l k = n*L := Nat.mul_assoc _ _ _
  rw [hh]
  unfold searchFee beginFee spawnFee cloudTime
  change r ≤ L at ha
  change k+1 ≤ L at hb
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

end WLMI.Half
