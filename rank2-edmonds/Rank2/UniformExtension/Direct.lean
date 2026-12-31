import Rank2.UniformExtension.Simulate
import Rank2.UniformExtension.Program

/-! Uniform small-characteristic simulation of an emitted source,
including its supplied generation allowance. Arithmetic and branching
are performed over the base field. The extension L, ground embedding
and injective list occur only in the postcondition. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

variable {d a m C w : ℕ} {K : Type} [Field K] [DecidableEq K]

def bill (C d a v t : ℕ) :=
  C*((d+1)+a+v+t)*Extension.logarithm d^3

theorem price (d a v t : ℕ)
    (h : (panels (width d)).emission+w ≤ C*width d^3) :
    launchTime d + 16 + 65*v + t + specialTime d a v (tariff (width d) w) t ≤
      bill (40000+512*C) d a v t := by
  have hd : width d ≤ 2*Extension.logarithm d := (stages_ok d).2
  have hi : initTime (width d) a ≤ initTime (2*Extension.logarithm d) a := by
    unfold initTime seedCost Extension.cellW Code.matCost
    gcongr
  have hc : tariff (width d) w ≤ 64*(C*(2*Extension.logarithm d)^3) :=
    Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)))
  unfold specialTime
  calc
    _ ≤ launchTime d + 16 + 65*v + t + (64*(d+1) + initTime (2*Extension.logarithm d) a + 16 +
        65*v + 64*(C*(2*Extension.logarithm d)^3)*t) := by gcongr
    _ ≤ _ := by
      unfold launchTime initTime seedCost Extension.cellW Code.matCost bill Extension.logarithm
      ring_nf
      omega

def Effective (C : ℕ) :=
  ∀ (d a m : ℕ) (P : Source d a m) (K : Type) [Field K] [DecidableEq K] (x : Vector K a),
    ∃ (L : Type) (_ : Field L) (_ : DecidableEq L) (f : K →+* L) (y : Vector L d),
      Function.Injective y.get ∧
      let t := play P y (x.map f)
      (direct P x).val = t.val ∧
      (direct P x).work ≤ bill C d a P.work t.work

theorem effective : ∃ C : ℕ, 0 < C ∧ Effective C := by
  obtain ⟨C,h⟩ := packed
  refine ⟨40000+512*C,by omega,?_⟩
  intro d a m P K _ _ x
  have hn : 0 < width d := degree_pos _
  obtain ⟨w,hc,hw⟩ := h (width d) hn
  have hb := startup K d
  have hv := (launched K d).1
  cases he : (launch K d).val with
  | basic z =>
    rw [he] at hv
    refine ⟨K,inferInstance,inferInstance,RingHom.id K,z,hv,?_⟩
    have hx : x.map (RingHom.id K) = x := by ext; simp
    simp only [direct,he,hx,true_and]
    have ht := price d a P.work (play P z x).work hc
    omega
  | tower z =>
    rw [he] at hv
    let L := AlgebraicClosure K
    let _ : DecidableEq L := Classical.decEq _
    let f := algebraMap K L
    obtain ⟨y,hy,hr,ht⟩ := special_ok f P x hv (hw K L)
    refine ⟨L,inferInstance,inferInstance,f,y,hy,?_⟩
    simp only [direct,he]
    refine ⟨hr,?_⟩
    apply le_trans _ (price _ _ _ _ hc)
    omega

/-- Under a rational height gauge the actual interpreter uses the
original source. The only additional scalars are the detection values
whose heights are bounded by UniformExtension.observed_bound. -/
theorem no_extension (f : Rating K) (P : Source d a m) (x : Vector K a) :
    (direct P x).val = (play P (detect K d).val.saved x).val ∧
    (direct P x).work = (detect K d).work + 24 + 65*P.work +
      (play P (detect K d).val.saved x).work := by
  have hp : (detect K d).val.small = 0 := by
    by_contra h
    obtain ⟨hi,hr,ht⟩ := small_char h
    exact Extension.large_gauge f ⟨_,hi⟩ hr (CharP.cast_eq_zero K _)
  simp only [direct,launch,hp,↓reduceDIte,true_and]

end Rank2.UniformExtension.Virtual
