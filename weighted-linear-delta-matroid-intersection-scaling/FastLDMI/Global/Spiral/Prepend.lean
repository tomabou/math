import FastLDMI.Global.Spiral.Preset

/-! # Charging scalar initialization on every upper operation -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


variable {T I W U X Y : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  {P : Pulse U} {g : U → Rack T I K}
  {data₁ : Data T I} {R τ fee : ℕ}

def start (p : Pulse U) (f : U → Task X Y) : Task X Y :=
  fun x y t => ∃ l, f p.val x y l ∧ t = p.time+1+l

theorem start_det {f : U → Task X Y}
    (u : (f P.val).Deterministic) : (start P f).Deterministic := by
  rintro x y z t k ⟨i,r,rfl⟩ ⟨j,w,rfl⟩
  obtain ⟨rfl,rfl⟩ := u r w
  exact ⟨rfl,rfl⟩

def staged (p : Pulse U) (f : U → Rack T I K) : Rack T I K where
  rebuild := start p (fun a => (f a).rebuild)
  watch w := start p (fun a => (f a).watch w)
  batch w := start p (fun a => (f a).batch w)
  update l Y C := do
    let a ← p
    (f a).update l Y C
  ready := (f p.val).ready
  balance := (f p.val).balance

theorem increase (t : P.time+1 ≤ j) (b : n+x ≤ y+fee*u) (s : 0 < u) :
    P.time+1+n+x ≤ y+(fee+j)*u := by
  rw [Nat.add_mul]
  have := t.trans (Nat.le_mul_of_pos_right _ s)
  omega


theorem prepend (s : (g P.val).Serves W data₁ N R τ fee)
    (t : P.time+1 ≤ j) (p : 0 < N) :
    (staged P g).Serves W data₁ N R τ (fee+j) := by
  refine ⟨start_det (f:=fun x => (g x).rebuild) s.build_det,
    fun a => start_det (f:=fun x => (g x).watch a) (s.watch_det a),
    fun a => start_det (f:=fun x => (g x).batch a) (s.batch_det a),?_,?_,?_,?_⟩
  · intro X α B D y U v l c h b a
    obtain ⟨G,w,n,x,i,z,o⟩ := s.build v l c h b a
    refine ⟨G,w,_,⟨n,x,rfl⟩,?_,z,o⟩
    have j₀ := t.trans (Nat.le_mul_of_pos_right j p)
    change P.time+1+n+(g P.val).balance w ≤ _
    rw [Nat.add_mul]
    omega
  · intro X α B D y U G w v l c h b a z o
    obtain ⟨Y,n,x,g',e⟩ := s.watch v l c h b a z o
    exact ⟨Y,_,⟨n,x,rfl⟩,⟨g'.ordinary,g'.cache⟩,increase t e p⟩
  · intro X α B D y U G w v l c h b a z o l₀
    obtain ⟨Y,n,y',r,x,i,g',e⟩ := s.batch v l c h b a z o l₀
    have h₀ : 0 < Dispatch.upper data₁.M r :=
      Nat.add_pos_left (Nat.mul_pos data₁.large (by omega)) _
    exact ⟨Y,_,y',r,⟨n,x,rfl⟩,i,⟨g'.ordinary,g'.cache⟩,increase t e h₀⟩
  intro X α B B' D E y U Y G J w δ v z h a b i c d l m
  have e := s.update v z h a b i c d l m
  exact ⟨e.1,increase t e.2 data₁.large⟩

end
end FastLDMI.Global.Spiral
