import Rank2.Large.OuterScale

/-! The first search stage for a compressed rank-two pencil. One program
works over every admissible field and with every admissible gauge. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Polynomial Pencil

variable {Q d n p m r G b h : ℕ} {R Z P : ℕ[X]}

def envelope (P : ℕ[X]) (Q : ℕ) := P.comp (X+X+C (Q+3)) + X + C 2

theorem ceiling (P : ℕ[X]) (Q b d m h : ℕ) :
    P.eval (b+h+2+d+m+Scale.size Q m) ≤ (envelope P Q).eval (b+d+m+h) := by
  unfold envelope
  rw [eval_add,eval_add,eval_comp,eval_add,eval_add,eval_C,eval_X,eval_C]
  apply le_trans _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  apply eval_mono P
  have hh := Scale.integer Q m
  unfold width at hh
  omega

theorem returned (P : ℕ[X]) (Q b d m h : ℕ) :
    b+h+2 ≤ h+(envelope P Q).eval (b+d+m) := by
  unfold envelope
  rw [eval_add,eval_add,eval_X,eval_C]
  omega

theorem fixed (u : Resources d m (Scale.size Q m) G R Z)
    (hP : ∀ d m r b, Round.peak G R Z d m r b ≤ P.eval (b+d+m+r))
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    Stage.Achieves (Fuel.code u hi hj) (2*m)
      (Stage.slack (199/200) (534*(Q+2)^3184) m)
      (54264310*Scale.size Q m^9584) (envelope P Q) := by
  intro K _ _ g b h z v₀ s t hz hv ht _
  have hb : b ≤ b+h+2 := by omega
  have ha : InputBound g (b+h+2) v₀ :=
    ⟨hv.1.mono hb,hv.2.1.mono hb,hv.2.2.mono hb⟩
  have ht' : Stage.Bounded g (b+h+2) t := fun i => (ht i).trans (by omega)
  obtain ⟨y,hy,hc,hw⟩ := Fuel.code_ok u hi hj ha ht' (Meeting.alphabet hz hb)
    (by omega) s
  exact ⟨y,hw.weaken le_rfl ((hP ..).trans (ceiling P Q b d m h)),
    fun i => (hy i).trans (returned P Q b d m h),
    hc.trans (Nat.add_le_add_left (Scale.target Q m) _)⟩

theorem speed (hs : Reach.Structure) (hr : Reach.Speed) (hm : Merge.ManySpeed 2 (1/4))
    {ε : ℝ} (he : 0 ≤ ε) : Stage.Batch ε := by
  obtain ⟨Q,l,G,R,Z,hR⟩ := resources hs hr hm
  obtain ⟨P,hP⟩ := Height.uniform G R Z
  refine ⟨534*(Q+2)^3184,l*(1+(Q+2)^33),Scale.constant Q,envelope P Q,
    Scale.positive Q,?_⟩
  intro d n p m h
  obtain ⟨u⟩ := hR _ (Scale.big Q m) d m (Scale.length Q m) ((Scale.grid Q l m).trans h.2.2)
  exact ⟨_,_,fixed u hP h.1 h.2.1,Scale.time Q m he⟩

end Rank2.Large.Batch
