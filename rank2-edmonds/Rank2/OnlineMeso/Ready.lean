import Rank2.OnlineMeso.Install

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}
open Forest.Stripe


theorem Pivot.available : Nonempty Pivot := by
  obtain ⟨Q,C,G,U,s⟩ := OnlinePivot.bank (by norm_num : (0:ℝ)<1)
  exact ⟨⟨Q,C,G,U,s⟩⟩

theorem SmallKit.available (h : Small ε) : ∃ f : SmallKit, ShortRated f.f.spec f.l ε := by
  obtain ⟨f,l,c,h,⟨e⟩⟩ := h
  exact ⟨⟨l,c,Guard.wrap f,by rw [Guard.spec_wrap];exact e⟩,by
    simp only [Guard.spec_wrap];exact h⟩

theorem HighKit.available (h : High ε) :
    ∃ f : HighKit, BandRated f.f.spec f.l (17/25) (18/25) ε := by
  obtain ⟨f,l,c,h,⟨e⟩⟩ := h
  exact ⟨⟨l,c,Guard.wrap f,by rw [Guard.spec_wrap];exact e⟩,by
    simp only [Guard.spec_wrap];exact h⟩

theorem MediumKit.available (h : Medium ε) :
    ∃ f : MediumKit, BandRated f.f.spec f.l (49/100) (17/25) ε := by
  obtain ⟨f,l,c,h,⟨e⟩⟩ := h
  exact ⟨⟨l,c,Guard.wrap f,by rw [Guard.spec_wrap];exact e⟩,by
    simp only [Guard.spec_wrap];exact h⟩

theorem Pivot.initial_ok (s : Pivot) (f : SmallKit) (hε : 0 < ε)
    (h : ShortRated f.f.spec f.l (ε/2)) : Warm (priced (s.initial f)) ε := by
  apply pricedWarm hε
  refine Short.valid s.bank (γ:=0) (half_pos hε) h ?_ ?_ ?_
  · intro m;unfold width;omega
  · intro m;norm_num
  linarith

theorem Pivot.last_ok (s : Pivot) (f : SmallKit) (hε : 0 < ε)
    (h : ShortRated f.f.spec f.l (ε/2)) :
    Rated (s.last f) (Stage.slack (49/100) 1) (fun _ => 0) (599/200+ε) := by
  refine Short.valid s.bank (γ:=49/100) (half_pos hε) h ?_ ?_ (by linarith)
  · intro m
    have hi := side_mono (n:=width m) (by unfold width;omega)
      (by norm_num : (49:ℝ)/100 ≤ 1)
    rw [side_one] at hi
    change 1*MM.side (width m) (49/100) ≤ 2*width m
    omega
  intro m
  rw [Stage.slack,one_mul]
  exact side_hi (show 0 < width m by unfold width;omega) (by norm_num)

theorem Pivot.system_ok (s : Pivot) (h : HighKit) (m : MediumKit) (f : SmallKit)
    (hε : 0 < ε)
    (hh : BandRated h.f.spec h.l (17/25) (18/25) (ε/2))
    (hm : BandRated m.f.spec m.l (49/100) (17/25) (ε/2))
    (hs : ShortRated f.f.spec f.l (ε/2)) (C : ℕ) :
    Rated (s.system h m f C) (Stage.slack (18/25) C) (fun _ => 0) (599/200+ε) :=
  thenRate (thenRate
    (Band.valid s.bank hε hh Forest.Stripe.high le_rfl C)
    (Band.valid s.bank hε hm Forest.Stripe.medium (by norm_num) 1))
    (s.last_ok f hε hs)

theorem warm (hε : 0 < ε) (hs : Small (ε/2)) :
    ∃ f c a, Warm f ε ∧ Nonempty (Executes f c a) := by
  obtain ⟨s⟩ := Pivot.available
  obtain ⟨f,hf⟩ := SmallKit.available hs
  exact ⟨_,_,_,s.initial_ok f hε hf,⟨s.warmRun f⟩⟩

/-- Exhaust the two bands, then invoke the short phase at most
ceil((m+1)^(49/100)) times. The program never reads the symbolic gap. -/
theorem middle (hε : 0 < ε) (hs : Small (ε/2))
    (hh : High (ε/2)) (hm : Medium (ε/2)) (C : ℕ) :
    ∃ f c a, Rated f (Stage.slack (18/25) C) (fun _ => 0) (599/200+ε) ∧
      Nonempty (BoundedExec f c a) := by
  obtain ⟨s⟩ := Pivot.available
  obtain ⟨f,hf⟩ := SmallKit.available hs
  obtain ⟨h,hh⟩ := HighKit.available hh
  obtain ⟨m,hm⟩ := MediumKit.available hm
  exact ⟨_,_,_,s.system_ok h m f hε hh hm hf C,⟨s.middleRun h m f C⟩⟩

end Rank2.OnlineMeso
