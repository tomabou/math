import Rank2.OnlineBatch.Uniform

/-! Instantiate the uniform scheme from asymptotic bounds. All shape
thresholds are fixed constants, independent of the future query. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Large.Batch Polynomial
open OnlineLocal.Border
variable {f : ToolsPlan} {g : OnlineMerge.Align}

theorem merges (h : OnlineMerge.Many g (1/4)) :
    ∃ (q l : ℕ) (Z : ℕ[X]), ∀ r ≥ q, ∀ d, l*r^33 ≤ d →
      ∃ x : MergeBank d r Z, x.align = g d := by
  obtain ⟨l,D,Z,_,h⟩ := h
  refine ⟨⌈D⌉₊+4,l,Z,?_⟩
  intro r hr d hd
  have h₁ : 1 ≤ r := by omega
  have h₂ : D ≤ r := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
  refine ⟨⟨g d,?_,?_⟩,rfl⟩
  · intro m u hm hu
    obtain ⟨w,hv,hw⟩ := h d m u ((Nat.mul_le_mul_left _ hu).trans hd)
    exact MergeBank.increase hv (MergeBank.bound h₁ h₂ (a:=1600) hm hu hw)
  intro m hm
  have hu : width 3 ≤ r^33 := (show 4 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
  have hm' : width m ≤ r^(2*17) := by
    unfold width
    exact (((Mono.const r 1).sum (Mono.one hm) h₁).shift (by omega))
  obtain ⟨w,hv,hw⟩ := h d m 3 ((Nat.mul_le_mul_left _ hu).trans hd)
  exact MergeBank.increase hv ((MergeBank.bound h₁ h₂ hm' hu hw).trans
    (Nat.pow_le_pow_right h₁ (by decide)))

theorem planned (hs : Reach.Structure) (ht : OnlineLocal.Border.Rated f)
    (hz : OnlineMerge.Many g (1/4)) :
    ∃ (Q l : ℕ) (s : Schedule Q l), Realized s f g := by
  obtain ⟨q,G,hM⟩ := Ordinal.families
  obtain ⟨v,l₁,Z,hZ⟩ := merges hz
  obtain ⟨l₂,w,R,hR⟩ := ht.tests
  let Q := 2000+q+v+w
  let l := (l₁+l₂)*(1+(Q+2)^33)
  have lower (d m r : ℕ) (hd : l*width m^2 ≤ d) (he : r=Scale.size Q m) :
      2000 ≤ r ∧ q ≤ r ∧ v ≤ r ∧ w ≤ r ∧ width m ≤ r^3200 ∧
      l₁*r^33 ≤ d ∧ l₂*width m^2 ≤ d := by
    subst r
    have hq : 2000+q+v+w ≤ Scale.size Q m := Scale.big _ _
    have h := (Scale.grid Q (l₁+l₂) m).trans hd
    exact ⟨by omega,by omega,by omega,by omega,Scale.length ..,
      (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)).trans h,
      (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_right ..)).trans h⟩
  let z := fun (d m r : ℕ) (hd : l*width m^2 ≤ d) (he : r=Scale.size Q m) =>
    hZ r (lower d m r hd he).2.2.1 d (lower d m r hd he).2.2.2.2.2.1
  let worker : ∀ d m r, l*width m^2 ≤ d → r=Scale.size Q m → Resources d m r G R Z :=
    fun d m r hd he => by
      let h := lower d m r hd he
      let y := (z d m r hd he).choose
      have hm := hM r h.2.1
      have hv := hM (r^8) (h.2.1.trans (Nat.le_self_pow (by decide) _))
      let x : Tester d m w R := ⟨fun j T _ _ => tested (f d j) T,
        fun j T _ _ hj => hR d j
          ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hj 1) _)).trans
            h.2.2.2.2.2.2) T⟩
      exact ⟨⟨h.1,h.2.2.2.2.1,hm.1,hm.2.1,hm.2.2,w,h.2.2.2.1,
        x,y.localCalls,hs⟩,y,hv.1,hv.2.1,hv.2.2⟩
  refine ⟨Q,l,⟨worker⟩,?_,?_,?_⟩
  · intros; rfl
  · intro d m r hd he n
    exact congrFun (congrFun (z d m r hd he).choose_spec n) 3
  intro d m r hd he n t
  exact congrFun (congrFun (z d m r hd he).choose_spec n) t

end Rank2.Online.Batch
