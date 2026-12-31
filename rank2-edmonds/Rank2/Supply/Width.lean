import Rank2.Supply.Pack
/-! One alphabet of quadratic length covers all restrictions. This
also handles arbitrary constant factors in the scheduling of k. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Polynomial History
variable {d n p m k w h q b t E j : ℕ} {δ ε : ℝ}

variable {c : Pack} {a : Gear d m k} {l : ℕ}


def stretch (E : ℕ) := 2 + 64*E

theorem slots_ge (hk : 0 < k) : k^2 ≤ slots k :=
  (Nat.pow_le_pow_right hk (show 2 ≤ 4 by decide)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem slots_le (hk : 0 < k) (he : k^7 ≤ E*width m) :
    width (slots k) ≤ stretch E * width m := by
  have hh := (Nat.pow_le_pow_right hk (show 4 ≤ 7 by decide)).trans he
  unfold stretch slots width at *
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

def demand (l E : ℕ) := 2+l+l*stretch E^2

theorem supply (hc : Factory c δ l) (hk : 0 < k) (he : k^7 ≤ E*width m)
    (hd : demand l E * width m ^ 2 ≤ d) :
    ∃ (a : Gear d m k) (w : ℕ), Available c a δ w := by
  have hp : 0 < width m := by unfold width;omega
  have hh : demand l E ≤ d :=
    (Nat.le_mul_of_pos_right _ (pow_pos hp _)).trans hd
  have ht : 2*m ≤ d := by
    have hu : m ≤ width m ^ 2 :=
      (show m ≤ width m by unfold width;omega).trans (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul (by unfold demand;omega : 2 ≤ demand l E) hu).trans hd
  have hs : l*width (slots k)^2 ≤ d := by
    have hg := Nat.mul_le_mul_left l (Nat.pow_le_pow_left (slots_le hk he) 2)
    rw [mul_pow,←mul_assoc] at hg
    exact (hg.trans (Nat.mul_le_mul_right _ (by unfold demand;omega : l*stretch E^2 ≤ demand l E))).trans hd
  have hk' : l*width (k^2)^2 ≤ d :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (slots_ge hk) 1) 2)).trans hs
  obtain ⟨s,w,hs',hw⟩ := hc.label d (2*m) (by unfold demand at hh;omega)
  obtain ⟨f,hf⟩ := hc.read _ _ hk'
  obtain ⟨g,hg⟩ := hc.read _ _ hs
  obtain ⟨r,hr⟩ := hc.solve _ _ hk'
  obtain ⟨t,ht'⟩ := hc.solve _ _ hs
  obtain ⟨u,hu⟩ := hc.update _ _ hs
  exact ⟨⟨⟨⟨f,r,s⟩,u⟩,ht,g,t⟩,w,hk,hs',hw,hf,hr,hu,hg,ht'⟩

end Rank2.Local.Improve

