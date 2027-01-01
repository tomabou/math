import FastLDMI.TS2.Recursive.Init
import FastLDMI.TS2.Recursive.Collect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

open Pulse (cell fmul fsub fneg finv ref bind_time bind_val ref_time ref_val
  fill fill_val fill_time test test_val test_time equal)
variable [DecidableEq K] {L : List (PairTable i K)}

open Scaling

abbrev Answer (i : ℕ) (K : Type) :=
  Store (Space i) K × PairTable i K × K

def witness (x : Answer i K) (y : Face i K) : Result i K :=
  ⟨y,x.1,x.2.1,x.2.2⟩

abbrev Solver (i : ℕ) (K : Type) :=
  Scaling.Task (PairTable i K × (Fin i → ℕ)) (Answer i K)

structure Supply (p : Solver i K) (N price : ℕ) : Prop where
  det : Scaling.Task.Deterministic p
  run : ∀ {B : PairTable i K}, Legal B → ∀ r : Fin i → ℕ, (∀ j, r j ≤ N) →
    ∃ x, Scaling.Task.Under p (B,r) x price ∧ ∃ y, Valid B r (witness x y)

def front (x : PairTable i K × (Fin i → ℕ)) := do
  let B ← Pulse.fst x
  let r ← Pulse.snd x
  let A ← init B
  Pulse.join A r

def back (x : Log i K) := do
  let s ← Pulse.fst x
  let L ← Pulse.snd x
  let z ← collect L
  Pulse.join s z

def exec {X Y : Type} (f : X → Pulse Y) : Task X Y :=
  fun x y t => (f x).val = y ∧ (f x).time = t

theorem unique {X Y : Type} (f : X → Pulse Y) : (exec f).Deterministic :=
  fun h u => ⟨h.1.symm.trans u.1,h.2.symm.trans u.2⟩

def compile (p : Logger i K) : Solver i K := ((exec front).seq p).seq (exec back)

theorem front_le (B : PairTable i K) (r : Fin i → ℕ) :
    (exec front).Under (B,r) (seed B,r) (1000*(i+1)^2+11) := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · simp [front,Pulse.fst,Pulse.snd,Pulse.join,init_val]
  simp only [front,bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  have := init_time B
  omega

theorem back_le (x : Log i K) {h : ℕ} (len : x.2.length ≤ h)
    (v : ∀ g ∈ x.2, Localized g) :
    (exec back).Under x (x.1,aggregate x.2) (600*(h+1)*(i+1)^2+11) := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · simp [back,Pulse.fst,Pulse.snd,Pulse.join,collect_val v]
  simp only [back,bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  have e : (collect x.2).time ≤ 600*(h+1)*(i+1)^2 := (collect_time _).trans (by gcongr)
  omega

def overhead (i h : ℕ) := 1000*(i+1)^2 + 600*(h+1)*(i+1)^2 + 24

theorem supply {p : Logger i K} {N h price : ℕ} (w : Logging p N h price) :
    Supply (compile p) N (price+overhead i h) := by
  refine ⟨@Task.Deterministic.seq _ _ _ ((exec front).seq p) (exec back)
    (@Task.Deterministic.seq _ _ _ (exec front) p (unique _) w.det) (unique _),?_⟩
  intro B legal r rle
  obtain ⟨x,a,len,A,y,v,k,o,hg⟩ := w.run legal.alternating (isolated B) legal.only r rle
  have e := v.trace
  have t := (Task.Under.seq (front_le B r) a).seq (back_le x len e.links)
  refine ⟨(x.1,aggregate x.2),?_,y,k.endstate,o,k.alt,hg,e.blocks.unit,e.blocks.diagonal,e.ne,v.output k⟩
  unfold overhead
  exact (show 1000*(i+1)^2+11+price+1+(600*(h+1)*(i+1)^2+11)+1 =
      price + (1000*(i+1)^2 + 600*(h+1)*(i+1)^2 + 24) by omega) ▸ t

end Recursive

end
end FastLDMI.TS2
