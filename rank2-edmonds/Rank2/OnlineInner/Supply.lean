import Rank2.Internal.SelectKit
import Rank2.OnlineBool.Library
import Rank2.OnlineFast.AvoidBound
import Rank2.OnlineMatrix.Rate
import Rank2.UniformMM.Verified
import Rank2.UniformElim.Speed

/-! The kits are assembled from fixed numerical configurations for all
dimensions. The panel width remains an explicit runtime parameter. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Polynomial
open Internal.Bridge (size frames size_pos frame_extent frame_side)

structure Supply where
  bit : UniformMM.Config
  radix : ℕ
  valid : 2 ≤ radix
  panel : UniformMM.Config
  clear : ℕ
  min : 2 ≤ clear
  square : UniformMM.Config

noncomputable def Supply.kit (S : Supply) (d m L : ℕ) : Kit d m L :=
  ⟨OnlineBool.library S.bit S.radix d m,
    Ordinal.product S.panel (size m) (Ax m) (Ax m) (Line L),
    OnlineFast.avoidRows S.clear d (Radar.size m) Radar.degree,
    Ordinal.product S.square (size m) (Ax m) (Ax m) (Ax m),
    Ordinal.inverse S.square (size m) (Ax m) (Ax m)⟩

def Supplies (S : Supply) (c : ℕ) (R : Rates) (ε : ℝ) : Prop :=
  ∀ d m : ℕ, c*width m ≤ d → ∃ t, (S.kit d m (frames m)).Valid (R.bill m t) ∧
    Allowed R ε m t

theorem supply {ε : ℝ} (hε : 0 < ε) : ∃ S c R, Supplies S c R ε := by
  obtain ⟨k,hk⟩ := OnlineFast.radix_for hε
  obtain ⟨A,P,hA,ha⟩ := OnlineFast.avoidance Radar.degree hk
  obtain ⟨B,l,D,H,hl,hD,hb⟩ := OnlineBool.library_speed hε
  obtain ⟨M,T,hT,ht⟩ := UniformMM.thin hε
  obtain ⟨G,U,hU,hg⟩ := UniformMM.square hε
  obtain ⟨V,hV,hu⟩ := UniformElim.of_square (by linarith : 2 < 9/4+ε) hg
  obtain ⟨r,hr⟩ := radar_width
  let S : Supply := ⟨B,l,hl,M,k,hk.min,G⟩
  let R : Rates := ⟨D,A,3*V+99,3*T+99,3*U+99,U,H,P,hD,hA,by positivity,by omega,by omega⟩
  refine ⟨S,capacity (2*k+Fast.allowance Radar.degree) (2*l) r,R,?_⟩
  intro d m hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := capacity_ok hd (hr m)
  have hn := size_pos m
  have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card]; exact Bridge.extent _
  have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
  have hj : Fintype.card (Line (frames m)) ≤ size m := by
    rw [Book.line_card]; exact frame_extent _
  have hp : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
    rw [Book.line_card]; exact frame_side _
  obtain ⟨wb,hwb,vb⟩ := hb d m h₂
  obtain ⟨wt,hwt,vt⟩ := Ordinal.product_speed ht hn (by linarith) hi hi hp hj
  obtain ⟨wa,hwa,va⟩ := ha d (Radar.size m) h₁
  obtain ⟨wg,hwg,vg⟩ := Ordinal.product_speed hg hn (by linarith) hi hi hi' hi
  obtain ⟨wu,hwu,vu⟩ := Ordinal.inverse_speed hu hn (by linarith) hi hi
  refine ⟨⟨wb,wt,wa,wg,wu⟩,
    ⟨hwb,hwt.weaken le_rfl (Nat.mul_le_mul_right _ ?_),hwa,
      hwg.weaken le_rfl (Nat.mul_le_mul_right _ ?_),hwu,Bridge.extent m,
      frame_extent m,h₃,h₄⟩,⟨vb,?_,va,?_,vu⟩⟩
  · change T ≤ 3*T+99
    omega
  · change U ≤ 3*U+99
    omega
  · simpa only [R,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using vt
  · simpa only [R,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using vg

end Rank2.OnlineInner
