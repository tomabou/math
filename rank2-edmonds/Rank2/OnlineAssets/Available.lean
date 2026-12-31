import Rank2.OnlineAssets.Stock
import Rank2.OnlineAssets.Engine
import Rank2.OnlineAssets.Catalogue
import Rank2.OnlineDelay.Ready
import Rank2.Forest.Provided

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial Forest.Epoch
open OnlineSchedule (Supply)
open UniformForest.Activation (recipe)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {f : Epoch.Rates}
    {T : Epoch.Assets f d m p}
theorem available_of {R : UniformMM.Config} (g : Family l) (hk : 2 ≤ k)
    (hs : Supply g.rates c t) {L : ℕ} (h : Prepared g R k L)
    (hi : OnlineInner.Executes g.inner a b) (hp : OnlineMerge.PairEC g.fuse) :
    Available g.rates.η := by
  refine ⟨g.rates,l,c,t,a+8192,b,rfl,?_⟩
  rw [← Guard.spec_wrap g] at hs h hi hp ⊢
  exact ⟨stock (Guard.wrap g) R k L hk hs h hi hp⟩

open Forest.Space Meso

theorem available (he : 0 < ε) (h : OnlineInner.Ready ε) : Available ε := by
  obtain ⟨v,a₁,b₁,hq,hi,⟨ei⟩⟩ := h
  obtain ⟨F₀,hp,⟨ep⟩⟩ := OnlineMerge.pairSpeed he
  obtain ⟨k,hf⟩ := OnlineFast.radix_for he
  obtain ⟨R,cc,A₀,hA,hR⟩ := linear he
  obtain ⟨c,D,P,drv,c₁,t₁,hc,⟨eu⟩⟩ := OnlineDelay.enhance he (OnlineDelay.ready he)
  obtain ⟨Q,hQ⟩ := Cache.rates P
  obtain ⟨U₀,G,A,ha₀⟩ := OnlineFeed.possible he
  obtain ⟨B,hB⟩ := Feeder.height_poly G
  obtain ⟨kit,E,U,hE,hU⟩ := OnlineBristle.available he
  obtain ⟨F,hF⟩ := Frame.Program.turn_poly
  obtain ⟨r,H,J,T,hH,hT⟩ := build he hp hR hA
  obtain ⟨X,hX⟩ := Allowance.peak_poly J T
  obtain ⟨u,I,Y,hI,hY⟩ := jobs he hq hi hR hA
  obtain ⟨w,L,M,N,hL,hN⟩ := UniformForest.Activation.available hf
  let f : Rates := ⟨ε,he,c,D,P,Q,hc,hQ,G,A,B,ha₀.1,U₀,ha₀,hB,E,U,hE,kit,hU,F,hF,
    H,J,T,X,hH,hX,I,Y,hI,L,M,N,hL,some drv⟩
  let l := u+(w+(15+r*500001))
  let i := 500003+2*(c+20)
  have hh : ∀ d m p, p ≤ 4*width m → l*width m^2 ≤ d →
      ∃ e : Assets f d m p, e.engine = makeEngine R F₀ d m p (i*width m) ∧
        e.jobs = catalogue R v d m ∧ e.wake = recipe d m k := by
    intro d m p hp hd
    unfold l at hd
    have h₁ : 1 ≤ width m := by unfold width;omega
    have h₂ : width m ≤ width m^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ h₁
    have h₃ : width (tests m) ≤ 500001*width m := by unfold tests width;omega
    have hx : u*width m^2 ≤ d := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
    have hy : (w+(15+r*500001))*width m^2 ≤ d :=
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd
    have hz : (15+r*500001)*width m ≤ d :=
      (Nat.mul_le_mul (Nat.le_add_left ..) h₂).trans hy
    have hr' := hY d m hx
    obtain ⟨t,hq',ht'⟩ := hN m d ((Nat.mul_le_mul (Nat.le_add_right ..) h₂).trans hy)
    have hj : r*width (tests m) ≤ d :=
      (Nat.mul_le_mul_left _ h₃).trans ((Nat.mul_assoc ..).ge.trans
        ((Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hz))
    have h₀ : 15 ≤ d := (Nat.le_mul_of_pos_right _ h₁).trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hz)
    have he' := hT d m p (span f m) (tests m) (f.space p hp) hj
    exact ⟨⟨h₀,_,he',_,hr',_,t,hq',ht'⟩,rfl,rfl,rfl⟩
  choose e he' using hh
  let g : Family l := ⟨f,e,v,F₀⟩
  have hz : Prepared g R k i := ⟨fun _ _ _ hp hd => (he' _ _ _ hp hd).1,
    fun _ _ _ hp hd => (he' _ _ _ hp hd).2.1,fun _ _ _ hp hd => (he' _ _ _ hp hd).2.2⟩
  let hs : Supply f c₁ t₁ := ⟨U₀,rfl,kit,rfl,Guard.wrap drv,
    by rw [Guard.spec_wrap],by rw [Guard.spec_wrap];exact eu⟩
  exact available_of g hf.min hs hz ei ep

end Rank2.OnlineAssets

