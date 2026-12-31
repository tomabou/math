import Rank2.OnlineExposure.Ready

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 190000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Device Program
open Internal.Bridge (size frames)
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


/-- All varying searches and shifts use the same executable controller.
The table of six-site recipes and the numerical kernel configurations
are fixed independently of both dimensions and field. -/
theorem engine_exists {ε : ℝ} (hε : 0 < ε) : ∃ E : Engine, Rated E.plan ε := by
  obtain ⟨table⟩ := Catalog.exists_table
  obtain ⟨k,hk⟩ := OnlineFast.radix_for hε
  obtain ⟨A,P,hA,ha⟩ := OnlineFast.avoidance Expose.Device.degree hk
  obtain ⟨M,B,hB,hb⟩ := UniformMM.thin hε
  obtain ⟨Q,C,_,hc⟩ := UniformMM.square hε
  obtain ⟨G,_,hg⟩ := UniformElim.of_square (by linarith : 2 < 9/4+ε) hc
  obtain ⟨J,hJ⟩ := Expose.Device.bound P B C C
  obtain ⟨D,hD,hq⟩ := Expose.Device.cost (B:=3*(B:ℝ)+99) hε hA (by positivity)
  let E : Engine := ⟨table,k,hk.min,M⟩
  refine ⟨E,Expose.Device.scale (2*k+Fast.allowance Expose.Device.degree),4*D,J,
    by positivity,?_⟩
  intro d m hm hd
  obtain ⟨hd₀,hd₁,hd₂⟩ := Expose.Device.wide hd
  have hn := Bridge.size_pos m
  have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card];exact Bridge.extent _
  have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
  have hl : Fintype.card (Line (frames m)) ≤ size m := by
    rw [Book.line_card];exact Bridge.frame_extent _
  have ht : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
    rw [Book.line_card];exact Bridge.frame_side _
  obtain ⟨w,hw,h₁⟩ := ha d (Expose.Device.count m) hd₂
  obtain ⟨r,hr,h₂⟩ := Ordinal.product_speed hb hn (by linarith) hi hi ht hl
  obtain ⟨t,hf,_⟩ := Ordinal.product_speed hc hn (by linarith) hi hi hi' hi
  obtain ⟨v,he,_⟩ := Ordinal.inverse_speed hg hn (by linarith) hi hi
  let f : Gear d m (frames m) := ⟨hd₀,hd₁,Bridge.frames_pos m,size m,Bridge.extent m,
    Bridge.frame_extent m,E.pick d m,w,P,hw,E.mult m (frames m),r,B*size m,hr⟩
  have matching : Matches E f := ⟨rfl,rfl⟩
  refine ⟨4*totalW f,matching.compiled hm (limitH m C C) (fun h => Expose.Device.limit hf he h)
    (fun h => hJ m h d),?_⟩
  rw [tally_ok,Nat.cast_mul,mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (hq ⟨m,w,r,h₁,h₂⟩) (by norm_num)


end Rank2.OnlineExposure
