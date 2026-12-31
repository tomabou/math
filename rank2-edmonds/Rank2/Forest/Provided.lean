import Rank2.Forest.Services

/-! Supply every routine with a common exponent slack. All arrays of
codes below are indexed by sizes or static finite labels alone. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Circuit Polynomial

variable {η : ℝ}

def Supplied (η : ℝ) :=
  ∃ (f : Rates) (c : ℕ), f.η = η ∧ ∀ d m p : ℕ, p ≤ 4*width m →
    c*width m^2 ≤ d → Nonempty (Assets f d m p)

theorem supplied (he : 0 < η) (hd : Delay.Speed η)
    (hp : Merge.PairSpeed 2 3 η) (ha : Fast.AvoidSpeed 2 η)
    (hs : Fast.SeparateSpeed η) (hi : Internal.Speed η) (hq : Decision.Speed η) :
    Supplied η := by
  obtain ⟨c,D,P,hc⟩ := hd
  obtain ⟨Q,hQ⟩ := Cache.rates P
  obtain ⟨U₀,G,A,ha₀⟩ := OnlineFeed.possible he
  obtain ⟨B,hB⟩ := Feeder.height_poly G
  obtain ⟨kit,E,U,hE,hU⟩ := OnlineBristle.available he
  obtain ⟨F,hF⟩ := Frame.Program.turn_poly
  obtain ⟨r,H,J,T,hH,hT⟩ := engine_speed he hp
  obtain ⟨X,hX⟩ := Allowance.peak_poly J T
  obtain ⟨u,I,Y,hI,hY⟩ := Inner.available he hq hi
  obtain ⟨w,L,M,N,hL,hN⟩ := Rebuild.supply he ha hs
  let f : Rates := ⟨η,he,c,D,P,Q,hc,hQ,G,A,B,ha₀.1,U₀,ha₀,hB,E,U,hE,kit,hU,F,hF,
    H,J,T,X,hH,hX,I,Y,hI,L,M,N,hL,none⟩
  refine ⟨f,u+(w+(15+r*500001)),rfl,?_⟩
  intro d m p hp hd
  have h₁ : 1 ≤ width m := by unfold width;omega
  have h₂ : width m ≤ width m^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ h₁
  have h₃ : width (tests m) ≤ 500001*width m := by unfold tests width;omega
  have hx : u*width m^2 ≤ d := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
  have hy : (w+(15+r*500001))*width m^2 ≤ d :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd
  have hz : (15+r*500001)*width m ≤ d :=
    (Nat.mul_le_mul (Nat.le_add_left ..) h₂).trans hy
  obtain ⟨r',hr'⟩ := hY d m hx
  obtain ⟨q,t,hq',ht'⟩ := hN m d ((Nat.mul_le_mul (Nat.le_add_right ..) h₂).trans hy)
  have hj : r*width (tests m) ≤ d :=
    (Nat.mul_le_mul_left _ h₃).trans ((Nat.mul_assoc ..).ge.trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hz))
  have h₀ : 15 ≤ d := (Nat.le_mul_of_pos_right _ h₁).trans
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hz)
  obtain ⟨e,he'⟩ := hT d m (span f m) (tests m) (Channel p) (f.space p hp) hj
  exact ⟨⟨h₀,e,he',r',hr',q,t,hq',ht'⟩⟩

end Rank2.Forest.Epoch
