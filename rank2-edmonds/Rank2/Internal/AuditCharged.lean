import Rank2.Internal.AuditStrategy
import Rank2.Forest.ExposureSpeed

/-! The same exposure contract with charged graph work. This
specialization retains the arithmetic and height estimates from the
numerical device. It uses the comparison strategy with explicit
parent arrays, crossing scans, path tables and index dispatch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit
open Internal Internal.Cut Expose Expose.Device Polynomial
open Internal.Bridge (frames size)
open scoped Classical

variable {m d : ℕ} {ε : ℝ} {P : ℕ[X]}

theorem compile_graph (f : Gear d m (frames m)) (o : Fin m) (j : ℕ → ℕ)
    (hl : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h : ℕ} {z : Fin d → K}
      {a : Left m K} {C : Mid m K} {b : Right m K}, Admissible g h z a C b →
      Bridge.Limit g h (absoluteH m h) (j h) a C b)
    (hp : ∀ h, max h (capH f (j h)) ≤ P.eval (h+d+m)) :
    ∃ q : Exposer d m, ExposeCorrect q (3*totalW f) P := by
  obtain ⟨p,hs⟩ := Play.startup f o
  refine ⟨(prepare d m (frames m)).seq p,?_⟩
  intro K _ _ g h z a C b e _ hm _
  have ht := hs (firstState e (hl e) _) (begins e hm _)
  refine (Yields.seq (prepare_ok e _) ht).weaken ?_ (hp h)
  have hh := Nat.mul_le_mul_right (unitFee (frames m)) (Play.budget m)
  rw [Nat.add_mul, Nat.mul_assoc 3] at hh
  unfold totalW startW Expose.Device.bill
  omega

theorem charged (hε : 0 < ε) : ExposeSpeed ε := by
  obtain ⟨a,A,P,hA,ha⟩ := Fast.avoidance degree hε
  obtain ⟨B,hB,hb⟩ := MM.thin hε
  obtain ⟨C,_,hc⟩ := MM.square hε
  obtain ⟨G,_,_,hg⟩ := Elim.speed_of_square (by linarith : 2 < 9/4+ε) (MM.square hε)
  obtain ⟨J,hJ⟩ := Expose.Device.bound P B C G
  obtain ⟨E,hE,hq⟩ := cost hε hA (Nat.cast_pos.mpr hB)
  refine ⟨Expose.Device.scale a,3*E,J,by positivity,?_⟩
  intro d m hm hd
  obtain ⟨hd₀,hd₁,hd₂⟩ := wide hd
  have hn := Bridge.size_pos m
  have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card]; exact Bridge.extent _
  have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
  have hk : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
    rw [Book.line_card]; exact Bridge.frame_side _
  obtain ⟨q,w,hw,h₁⟩ := ha d (count m) hd₂
  obtain ⟨F,r,hr,h₂⟩ := hb _ hn _ _ _ hi' hi' hk
  obtain ⟨f,t,hf,_⟩ := hc _ hn _ _ _ hi' hi' hi'
  obtain ⟨e,v,he,_⟩ := hg _ hn _ _ hi hi
  let u : Gear d m (frames m) := ⟨hd₀,hd₁,Bridge.frames_pos m,size m,Bridge.extent m,
    Bridge.frame_extent m,q,w,P,hw,F,r,B*size m,hr⟩
  obtain ⟨p,hp⟩ := compile_graph u ⟨0,by omega⟩ (limitH m C G)
    (fun hi => limit hf he hi) (P := J) (fun h => hJ m h d)
  refine ⟨p,_,hp,?_⟩
  rw [tally_ok,Nat.cast_mul,mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (hq ⟨m,w,r,h₁,h₂⟩) (by norm_num)

end Rank2.Audit
