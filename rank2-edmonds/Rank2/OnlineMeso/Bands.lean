import Rank2.OnlineMeso.Halves

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}
open Reset Forest.Stripe


namespace Band
variable (s : Bank Q C G 1 U)

noncomputable def source (f : Band) (α γ : ℝ) (B : ℕ) : Plan :=
  fun d n p m => halves (fun k => once s (f d n p m k))
    (MM.side (width m) α) B (Meso.depth m) (MM.side (width m) γ)

@[noinline,nospecialize] def atIndices (f : Guard Band) (lo hi : Guard ℝ) (e : BandEC f.spec l c lo.spec hi.spec)
    (hle : lo.spec ≤ hi.spec) (B : ℕ) (hb : 2 ≤ B) (hu : Stage.Size d n p m l)
    (t : ℕ × ℕ × ℕ)
    (ht : t = (Meso.depth m,MM.side (width m) lo.spec,MM.side (width m) hi.spec)) :
    EC (source s f.spec lo.spec hi.spec B d n p m) (meter (price c+6) m) 5 := by
  have hp : 0 < width m := by unfold width;omega
  have hi : 0 < t.2.1 := by rw [ht];exact side_pos hp _
  have hj : t.2.1 ≤ t.2.2 := by rw [ht];exact side_mono hp hle
  have hc : meter (price c) m + 6 ≤ meter (price c+6) m := by
    simpa only [meter,Nat.zero_mul,Nat.add_zero] using slack (price c) 0 6 m
  refine EC.adjust (halvesEC (q₀:=fun k => once s (f.spec d n p m k)) t.2.1 B t.2.2
    ?_ (fun _ _ _ => once_floor s _) hb hi hc t.1 t.2.2 hj le_rfl) ?_
  · intro k hk hk'
    rw [ht] at hk hk'
    exact lapsRun s (c:=c) (e d n p m k hu hk hk') (B*k)
  rw [ht]
  rfl

def online (f : Guard Band) (lo hi : Guard ℝ) (e : BandEC f.spec l c lo.spec hi.spec)
    (v : OnlineSchedule.Pair lo.spec hi.spec) (hle : lo.spec ≤ hi.spec) (B : ℕ) (hb : 2 ≤ B) :
    OnSize (source s f.spec lo.spec hi.spec B) l (price c+6+32) 38 := by
  intro d n p m h
  have hu := endpoints_ok v m
  refine EC.mono (EC.prepareEq (fun _ => endpoints v.row v.col m)
    hu.1 hu.2.1 hu.2.2 (atIndices s f lo hi e hle B hb h) ?_) ?_ le_rfl
  · unfold source
    intro K _ _ g x
    exact halves_floor _ (once_floor s _) hb (side_pos (by unfold width;omega) _) g x
  simpa only [meter,Nat.zero_mul,Nat.add_zero] using slack (price c+6) 0 32 m

theorem valid {f : Band} (hε : 0 < ε) (h : BandRated f l α γ (ε/2))
    (hb : MiddleBand α β γ) (hg : γ ≤ 18/25) (A : ℕ) :
    Rated (restrict (source s f α γ (A+2)) l)
      (Stage.slack γ A) (Stage.slack α 1) (599/200+ε) := by
  obtain ⟨D,P,hD,hq⟩ := h
  obtain ⟨H,hH⟩ := reset_polynomial G Q P
  obtain ⟨D',hD',hl⟩ := clock_bound hε
  have hf := fee_pos Q hD
  let B := A+2
  have hB : 2 ≤ B := by unfold B;omega
  have hv : (0:ℝ) < B*fee Q D := by unfold B;positivity
  refine ⟨l,D'*(B*fee Q D),Meso.peak (3*B) H,mul_pos hD' hv,?_⟩
  intro d n p m hu
  let i := MM.side (width m) α
  let j := MM.side (width m) γ
  have hm : 0 < width m := by unfold width;omega
  have hi : 0 < i := side_pos hm _
  have hi' : i ≤ j := side_mono hm hb.right
  have hj : j ≤ width m := by simpa using side_mono hm (hg.trans (by norm_num : (18:ℝ)/25 ≤ 1))
  let R := B*fee Q D
  let dur := R*(width m:ℝ)^(599/200+ε/2)
  have hs (k : ℕ) (h₁ : i ≤ k) (h₂ : k ≤ j) :
      Attains (laps (once s (f d n p m k)) (B*k)) (B*k) k (B*width m) dur H := by
    obtain ⟨w,hk,hw⟩ := hq d n p m k hu h₁ h₂
    have hk' : (k:ℝ) ≤ 2*(width m:ℝ)^γ :=
      (Nat.cast_le.mpr h₂).trans (side_hi hm hb.nonneg)
    have ha := laps_ok (once_ok s hk hH hu.1 hu.2.1) (B*k)
    have hu' := mul_le_mul_of_nonneg_left (fee_bound Q hk' (by linarith) hw)
      (Nat.cast_nonneg (α:=ℝ) B)
    exact ha.weaken le_rfl le_rfl (Nat.mul_le_mul_left _ (h₂.trans hj)) (by
      unfold dur R;rw [Nat.cast_mul];linarith only [hu'])
  have hc : Stage.slack γ A m ≤ B*j := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hd : i ≤ Stage.slack α 1 m := by rw [Stage.slack,one_mul];exact le_rfl
  obtain ⟨w,hq,hw⟩ := (halves_complete (q₀:=fun k => once s (f d n p m k))
    hB hi hi' hj hs).weaken hc hd le_rfl (clock_total m hv (hl m))
  rw [restricted hu]
  exact ⟨_,hq.done le_rfl,hw⟩

end Band

end Rank2.OnlineMeso
