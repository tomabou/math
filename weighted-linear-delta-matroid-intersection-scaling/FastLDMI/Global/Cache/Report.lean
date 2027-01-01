import FastLDMI.Global.Cache.Install

/-! # Preparing a compressed root search with no ghost inputs -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}


namespace Rig
variable {r : Rig T I K n} {x : Dock T I K n}


open Pulse Finder

abbrev Request (T I K : Type) :=
  Store (Axes T I) K × Cargo T I K × Finset T × ℕ × ℕ

abbrev Exposed (T I K : Type) :=
  Store (Axes T I) K × Square T I K × (Axes T I → Spoke.Cell (Axes T I) K) ×
    Finset T × ℕ × ℕ

def present (r : Rig T I K n) (X : Store (Axes T I) K) (x : Dock T I K n)
    (rest : Finset T × ℕ × ℕ) := do
  let z ← r.execute fun q => readout q r.src X x
  let B ← Pulse.fst z
  let c ← Pulse.snd z
  let b ← Pulse.join c rest
  let h ← Pulse.join B b
  Pulse.join X h

def prepare (r : Rig T I K n) (z : Request T I K) : Pulse (Option (Exposed T I K)) := do
  let X ← Pulse.fst z
  let a ← Pulse.snd z
  let C ← Pulse.fst a
  let rest ← Pulse.snd a
  let b ← take n C
  Pulse.cases b (fun _ => ref none) fun x => do
    let p ← r.present X x rest
    ref (some p)

def readCost (r : Rig T I K n) := r.overhead + price r.device

theorem prepare_ok (r : Rig T I K n) (X : Store (Axes T I) K)
    (x : Dock T I K n) (rest : Finset T × ℕ × ℕ) :
    let p := readout r.device r.src X x
    let z := r.prepare (X,stored x,rest)
    z.val = some (X,p.val.1,p.val.2,rest) ∧
      (p.time ≤ price r.device → z.time + 8 ≤ r.readCost) := by
  have h := r.run (fun q => readout q r.src X x)
  simp only [prepare,bind_time,bind_val,Pulse.fst,Pulse.snd,(take_ok x).1,Pulse.cases,
    present,h.1,h.2,Pulse.join,ref_time,ref_val,readCost,overhead]
  exact ⟨trivial,by have := (take_ok x).2; intro;omega⟩

theorem exposed (r : Rig T I K n) (v : Marked.Prepared r.M (largeLimit r.N) F X L)
    (u : r.resident F X G) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (rest : Finset T × ℕ × ℕ) :
    ∃ (Y : Badge.Info (Axes T I) K), ∃ z,
      Badge.Ready (plant F) All X.toBed L Y ∧
      Spoke.Range r.γ ((largeLimit r.N+1)*r.M) univ X.m Y z ∧
      let y := r.prepare (X,G,rest)
      y.val = some (X,Tape.table Y.physical (plant F).mat,z,rest) ∧
        y.time + 8 ≤ r.readCost := by
  obtain ⟨x,rfl,w⟩ := u
  obtain ⟨Y,p,⟨h,t⟩,b⟩ := readout_ok (prior v strict le_rfl) w r.src
  have g := r.prepare_ok X x rest
  rw [Payout.inside_all] at p
  refine ⟨Y,(readout r.device r.src X x).val.2,p,?_,?_,g.2 b⟩
  · rw [Nat.add_mul,one_mul]; exact t
  rw [g.1,h]

end Rig

end
end FastLDMI.Global.Cache
