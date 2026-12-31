import Rank2.Device.Phase.Board

/-! The certificates for the logical schedules can be chosen by classical
choice. Their per-dimension content is erased. The routines in Board use
integer bisection and fixed multiplication tables instead. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Rank2.Device.Phase
open Online Forest Forest.Epoch OnlineOverall OnlineSchedule
open OnlineMeso (Pivot ShortRated BandRated)
variable {l c t a b q : ℕ} {X : Type} {ε α β γ : ℝ}

private theorem certified : OnlinePhase.Certified :=
  OnlinePhase.certified OnlineLoop.available

variable (e : Equipment l c t a b q)

/-- The same low-gap geometry works both for the numerical search
and for the stationary step on one- and two-column subproblems. -/
theorem low_ok (hf : e.rates.spec.η ≤ 1) (hs : Short ε e.rates.spec.η) :
    ∃ s : Low, ShortRated (short e s).f.spec (short e s).l ε ∧
      ∃ D P, 0 < D ∧ OnlineLocal.StationRun.Available
        (station e s).f.spec ε (station e s).l D P := by
  obtain ⟨h,L,D,hD,hs⟩ := hs (Finance.coefficient e.rates.spec+6)
  choose j hv using hs
  have vp : ShortPlaced j h L := fun m n p hn hp => (hv m n p hn hp).1
  refine ⟨⟨h,L,Guard.wrap j,by rw [Guard.spec_wrap];exact vp⟩,?_⟩
  simp only [short,station,Guard.spec_wrap]
  constructor
  · obtain ⟨P,hP⟩ := Upper.phase e.rates.spec L
    refine ⟨D,P,hD,?_⟩
    intro d n p m hr
    rw [e.short_eq j hr]
    have v := vp m n p hr.1 hr.2.1
    have hh := certified.rated (e.plans d m p hr.2.1 hr.2.2) _ (Q:=P) hf
      (fun c u => hP _ v.height c d u)
    rw [← v.gap] at hh
    exact ⟨_,hh,(hv _ _ _ _ _).2.1⟩
  obtain ⟨P,hP⟩ := Upper.still e.rates.spec L
  refine ⟨D,P,hD,?_⟩
  intro d m p hd _ hp
  rw [e.serve_eq j hd hp]
  have v := vp m 0 p (Nat.zero_le _) (Equipment.small_columns hp)
  exact certified.serves _ _ hf v.single.symm
    (fun c u => hP _ v.height c u d) (fun Y Z => (hv _ _ _ _ _).2.2 (drop Y Z))

theorem track_ok (hf : e.rates.spec.η ≤ 1)
    (hs : OnlineSchedule.Range α β γ ε e.rates.spec.η) :
    ∃ s : Track α β γ, BandRated (e.band s.layout.spec) l α γ ε := by
  obtain ⟨h,L,D,hD,hs⟩ := hs (Finance.coefficient e.rates.spec+6)
  choose j hv using hs
  have vp : BandPlaced j h β L := fun m n p k hn hp hk hu => (hv m n p k hn hp hk hu).1
  obtain ⟨P,hP⟩ := Upper.phase e.rates.spec L
  refine ⟨⟨h,L,Guard.wrap j,by rw [Guard.spec_wrap];exact vp⟩,?_⟩
  simp only [Guard.spec_wrap]
  refine ⟨D,P,hD,?_⟩
  intro d n p m k hr hk hu
  rw [e.band_eq j hr hk hu]
  have v := vp m n p k hr.1 hr.2.1 hk hu
  have hh := certified.rated (e.plans d m p hr.2.1 hr.2.2) _ (Q:=P) hf
    (fun c u => hP _ v.height c d u)
  rw [← v.gap] at hh
  exact ⟨_,relax hh,(hv _ _ _ _ _ _ _ _).2⟩

variable {mk : X → Resources}

theorem restarts (h : Supplies mk) : Restarts (start mk) := by
  intro ε hε
  obtain ⟨η,hη,hf,hs,_⟩ := all_fees (half_pos hε)
  obtain ⟨x,hx⟩ := h η hη
  rw [← hx] at hf hs
  let r := equipment (mk x)
  obtain ⟨s,hv,_⟩ := low_ok r hf hs
  obtain ⟨p⟩ := Pivot.available
  refine ⟨⟨⟨x,s⟩,p⟩,?_⟩
  simp only [start,warm,Guard.spec_wrap]
  exact p.initial_ok (short r s) hε hv

theorem serves (h : Supplies mk) : Serves (localRun mk) := by
  intro ε hε
  obtain ⟨η,hη,hf,hs,_⟩ := all_fees hε
  obtain ⟨x,hx⟩ := h η hη
  rw [← hx] at hf hs
  obtain ⟨s,_,hv⟩ := low_ok (equipment (mk x)) hf hs
  exact ⟨⟨x,s⟩,hv⟩

theorem finishes (h : Supplies mk) : Finishes (finish mk) := by
  intro ε hε B
  obtain ⟨η,hη,hf,hs,hm,hh⟩ := all_fees (half_pos hε)
  obtain ⟨x,hx⟩ := h η hη
  rw [← hx] at hf hs hm hh
  let r := equipment (mk x)
  obtain ⟨s,hv,_⟩ := low_ok r hf hs
  obtain ⟨m,h₁⟩ := track_ok r hf hm
  obtain ⟨u,h₂⟩ := track_ok r hf hh
  obtain ⟨p⟩ := Pivot.available
  refine ⟨⟨⟨⟨x,s⟩,p⟩,u,m,B⟩,?_⟩
  simp only [finish,bands,Guard.spec_wrap]
  apply p.system_ok (high r u) (medium r m) (short r s) hε _ _ hv
  · simpa only [high,Guard.spec_wrap] using h₂
  · simpa only [medium,Guard.spec_wrap] using h₁

end Rank2.Device.Phase
