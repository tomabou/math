import Rank2.Internal.Bills
import Rank2.Internal.Speed
import Rank2.Fast.LabelBound

/-! Instantiating all matrix, label and polynomial subroutines. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Polynomial
open Bridge (frames size size_pos frame_extent frame_side)

variable {ε : ℝ} {m d c b r : ℕ}

theorem library_speed (hε : 0 < ε) : BoolMM.LibrarySpeed (9/4+ε) := by
  have hs : (2:ℝ) ≤ 9/4+ε/2 := by linarith
  have he := BoolMM.library (half_pos hε) hs
    (BoolMM.speed hs (MM.square (half_pos hε))) (Fast.labels (half_pos (half_pos hε)))
  rwa [show (9:ℝ)/4+ε/2+ε/2 = 9/4+ε by ring] at he

theorem radar_width :
    ∃ c : ℕ, ∀ m, width (Radar.size m) ≤ c * width m := by
  obtain ⟨D,_,h⟩ := (radar_growth (id : ℕ → ℕ)).pre (by norm_num) 1
  refine ⟨⌈D⌉₊,fun m => ?_⟩
  have he := h m
  rw [Real.rpow_one] at he
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil D) (by positivity))

def capacity (c b r : ℕ) := c*r + b + threshold + 6

theorem capacity_ok (h : capacity c b r * width m ≤ d)
    (hr : width (Radar.size m) ≤ r*width m) :
    c*width (Radar.size m) ≤ d ∧ b ≤ d ∧ threshold ≤ d ∧ 5 < d := by
  have hx := Nat.mul_le_mul_left c hr
  rw [← Nat.mul_assoc] at hx
  unfold capacity at h
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at h
  have hp : 0 < width m := by unfold width; omega
  have hb := Nat.le_mul_of_pos_right b hp
  have ht := Nat.le_mul_of_pos_right threshold hp
  omega

theorem available (hε : 0 < ε) :
    ∃ (c : ℕ) (R : Rates), ∀ d m : ℕ, c*width m ≤ d →
      ∃ (E : Kit d m (frames m)) (t : Times), E.Valid (R.bill m t) ∧ Allowed R ε m t := by
  obtain ⟨c,A,P,hA,ha⟩ := Fast.avoidance Radar.degree hε
  obtain ⟨b,D,B,hD,hb⟩ := library_speed hε
  obtain ⟨T,hT,ht⟩ := MM.thin hε
  obtain ⟨G,hG,hg⟩ := MM.square hε
  obtain ⟨U,V,hV,hu⟩ := Elim.speed_of_square (by linarith : 2 < 9/4+ε) (MM.square hε)
  obtain ⟨r,hr⟩ := radar_width
  let R : Rates := ⟨D,A,V,T,G,U,B,P,hD,hA,hV,hT,hG⟩
  refine ⟨capacity c b r,R,?_⟩
  intro d m hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := capacity_ok hd (hr m)
  have hn := size_pos m
  have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card]; exact Bridge.extent _
  have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
  have hk : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
    rw [Book.line_card]; exact frame_side _
  obtain ⟨M,wM,hM,vM⟩ := hb d m h₂
  obtain ⟨J,wJ,hJ,vJ⟩ := ht _ hn _ _ _ hi' hi' hk
  obtain ⟨F,wF,hF,vF⟩ := ha d (Radar.size m) h₁
  obtain ⟨S,wS,hS,vS⟩ := hg _ hn _ _ _ hi' hi' hi'
  obtain ⟨I,wI,hI,vI⟩ := hu _ hn _ _ hi hi
  exact ⟨⟨M,J,F,S,I⟩,⟨wM,wJ,wF,wS,wI⟩,
    ⟨hM,hJ,hF,hS,hI,Bridge.extent m,frame_extent m,h₃,h₄⟩,⟨vM,vJ,vF,vS,vI⟩⟩

end Rank2.Internal.Star
