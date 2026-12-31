import Rank2.Device.Assets.Compile
import Rank2.Device.Assets.Delay
import Rank2.OnlineAssets.Available

/-! Instantiate every procedure field of the lower-level controller.
The proof chooses numerical coefficients and six-site recipes once for
a requested exponent. The compiler needs neither a variable-size
circuit builder nor an implementation of a phase as additional input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace Rank2.Device.Assets
open Online Online.Ordinal OnlineAssets
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial Forest.Epoch
open UniformForest.Activation (recipe)
open Forest.Space Meso

theorem supplies : Supplies compile := by
  intro ε he
  obtain ⟨v,hq,hi⟩ := Inner.exists_spec he
  obtain ⟨k₀,hf₀⟩ := OnlineFast.radix_for he
  obtain ⟨W,C₀,_,hW⟩ := UniformMM.square he
  let F₀ := OnlineMerge.fuse W k₀
  have hp : OnlineMerge.Pair F₀ ε := OnlineMerge.pairs hf₀ hW
  obtain ⟨k,hf⟩ := OnlineFast.radix_for he
  obtain ⟨R,cc,A₀,hA,hR⟩ := linear he
  obtain ⟨part,moves,c,D,P,drv,hc,hdr⟩ := delayed he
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
        e.jobs = catalogue R v.plan d m ∧ e.wake = recipe d m k := by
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
  let g : Family l := ⟨f,e,v.plan,F₀⟩
  have hz : Prepared g R k i := ⟨fun _ _ _ hp hd => (he' _ _ _ hp hd).1,
    fun _ _ _ hp hd => (he' _ _ _ hp hd).2.1,fun _ _ _ hp hd => (he' _ _ _ hp hd).2.2⟩
  let x : Params := ⟨v,W,k₀,k,R,U₀,kit,part,moves,l,i,hf₀.min,hf.min⟩
  let spec : Correct x := ⟨g,drv,hz,rfl,rfl,rfl,rfl,rfl,hdr⟩
  let z : Input := ⟨x,Guard.wrap ε,spec,by rw [Guard.spec_wrap]⟩
  exact ⟨z,(parameter z).trans (Guard.spec_wrap ε)⟩

end Rank2.Device.Assets
