import Rank2.Forest.ExposurePeak
import Rank2.Integral
import Rank2.Fast.AvoidBound

/-! A deterministic charged construction of the first
regular exposure, from active two-site conditions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play Polynomial
open Internal.Bridge (size frames)
open scoped Classical
variable {α : Type} {L m k w r N H h j : α → ℕ} {ε : ℝ}

variable {A B : ℝ}

structure Summary (A B ε : ℝ) where
  m : ℕ
  w : ℕ
  r : ℕ
  pick : (w:ℝ) ≤ A*(width (count m):ℝ)^(1+ε)
  thin : (r:ℝ) ≤ B*(size m:ℝ)^(2+ε)

theorem cost (hε : 0 < ε) (hA : 0 < A) (hB : 0 < B) :
    ∃ E : ℝ, 0 < E ∧ ∀ p : Summary A B ε,
      (tally p.m (frames p.m) p.w p.r : ℝ) ≤ E*(width p.m:ℝ)^(5/2+ε) := by
  let m := fun p : Summary A B ε => p.m
  have hw := Growth.scale hA (by linarith : 0 ≤ 1+ε)
    ((count_growth m).pre (by norm_num) 1) (g := fun p => p.w)
    (fun p => p.pick)
  have hr := Growth.scale hB (by linarith : 0 ≤ 2+ε)
    (Bridge.size_growth m) (g := fun p => p.r) (fun p => p.thin)
  exact tally_growth hε hw hr

theorem limit {m d t v h C G : ℕ} {f : Dense.Product m} {e : Dense.Inverter m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {z : Fin d → K}
    {a : Left m K} {b : Right m K} {M : Mid m K}
    (hf : MM.Valid f t (C*size m)) (he : Elim.Gauss e v (4*size m) (G*(4*size m)))
    (hi : Admissible g h z a M b) :
    Bridge.Limit g h (absoluteH m h) (limitH m C G h) a M b := by
  have hc : h+2 ≤ absoluteH m h := by unfold absoluteH coordinateH; omega
  have hh : h ≤ absoluteH m h := by omega
  exact Bridge.Storage.limit hf he (Bridge.extent m) (Small.mono hi.low.1.2.1 hh)
    (Small.mono hi.low.1.2.2.1 hh) (Small.mono hi.low.1.2.2.2 hh) hc

theorem speed (hε : 0 < ε) : ExposeSpeed ε := by
  obtain ⟨a,A,P,hA,ha⟩ := Fast.avoidance degree hε
  obtain ⟨B,hB,hb⟩ := MM.thin hε
  obtain ⟨C,_,hc⟩ := MM.square hε
  obtain ⟨G,_,_,hg⟩ := Elim.speed_of_square (by linarith : 2 < 9/4+ε) (MM.square hε)
  obtain ⟨J,hJ⟩ := bound P B C G
  obtain ⟨E,hE,hq⟩ := cost hε hA (Nat.cast_pos.mpr hB)
  refine ⟨scale a,E,J,hE,?_⟩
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
  let K : Gear d m (frames m) := ⟨hd₀,hd₁,Bridge.frames_pos m,size m,Bridge.extent m,
    Bridge.frame_extent m,q,w,P,hw,F,r,B*size m,hr⟩
  obtain ⟨p,hp⟩ := compile K ⟨0,by omega⟩ (limitH m C G)
    (fun hi => limit hf he hi) (P := J) (fun h => hJ m h d)
  refine ⟨p,_,hp,?_⟩
  rw [tally_ok]
  exact hq ⟨m,w,r,h₁,h₂⟩

end Rank2.Expose.Device

