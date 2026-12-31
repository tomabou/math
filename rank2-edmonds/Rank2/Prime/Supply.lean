import Rank2.Prime.Dispatch
import Rank2.Prime.FlashCost
import Rank2.Prime.WeightSpeed

/-! A common tariff for Boolean matrix tasks, weighted tasks and protected displacements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}

open Numeric.Flash

structure Supply (d m : ℕ) where
  o : Fin m
  lib : BoolMM.Library d m
  weight : Rule → WeightCode d m
  choose : Choice d m

open Star.Scout (seekW probeW probeH)
structure Available (E : Supply d m) (T : Tariff m) (need : Bool) : Prop where
  order : 5 ≤ m
  grid : 3 ≤ d
  basic : ∃ w P, BoolMM.Correct E.lib w P ∧ seekW m allowance w ≤ T.time ∧
    probeW m allowance w ≤ T.time ∧
    ∀ h, probeH m h (Atomic.roof allowance h) P ≤ T.raise h
  weight : need = true → ∀ r, ∃ w P, WeightCorrect r (E.weight r) w P ∧ w ≤ T.time ∧
    ∀ h, P.eval (h+d+m) ≤ T.raise h
  shift : need = true → ∃ w P, Fast.Avoids E.choose w P ∧ time m w ≤ T.time ∧
    ∀ h, peak m h P ≤ T.raise h

structure Ready (g : Gauge K) (h : ℕ) (z : Fin d → K) (W : Cells m K) : Prop where
  tiny : 2 ≤ h
  alphabet : Stage.Alphabet g h z
  low : Low g h (TableW m) W

namespace Ready
omit [DecidableEq K] in
theorem mono (hr : Ready g h z W) (he : h ≤ l) : Ready g l z W :=
  ⟨hr.tiny.trans he,⟨hr.alphabet.1,fun i => (hr.alphabet.2 i).trans he⟩,hr.low.mono he⟩
omit [DecidableEq K] in
theorem raised (hr : Ready g h z W) (T : Tariff m) (n : ℕ) : Ready g (T.horizon n h) z W :=
  hr.mono (T.wide ..)

omit [DecidableEq K] in
theorem input (hr : Ready g h z W) : Low g h (WeightInput d m) (z,W) :=
  ⟨hr.alphabet.2,hr.low⟩
end Ready

variable {E : Supply d m} {need : Bool}
namespace Available

open BoolMM Star.Scout
variable {p q r : Test2 A m} {X Y Z : Relation m} {f : Test m}

theorem seek (ha : Available E T need)
    (hp : Rules g p x X allowance (Atomic.roof allowance h))
    (hq : Rules g q x Y allowance (Atomic.roof allowance h))
    (hr : Rules g r x Z allowance (Atomic.roof allowance h))
    (ht : ∀ i t j, f i t j ↔ targets X Y Z i t j) :
    Executes T g h 1 (Star.Scout.seek E.o E.lib p q r) x (Found f) := by
  obtain ⟨w,P,h₁,h₂,-,-⟩ := ha.basic
  exact Executes.first T (seek_ok E.o h₁ hp hq hr ht) h₂ (T.bits h)

theorem probe (ha : Available E T need)
    {a b : Label A m} {v u : Values m K} {c : Code A (Point d)}
    (hp : Rules g p x X allowance (Atomic.roof allowance h))
    (hq : Rules g q x Y allowance (Atomic.roof allowance h))
    (hr : Rules g r x Z allowance (Atomic.roof allowance h))
    (hc : Cost g c x z 0 h) (hz : Stage.Alphabet g h z)
    (hv : Charges g a x v allowance (Atomic.roof allowance h))
    (hu : Charges g b x u allowance (Atomic.roof allowance h))
    (ht : ∀ i t j, f i t j ↔ mismatch X Y Z v u i t j) :
    Executes T g h 1 (Star.Scout.probe E.o E.lib p q r c a b) x (Found f) := by
  obtain ⟨w,P,h₁,-,h₂,h₃⟩ := ha.basic
  exact Executes.first T (probe_ok E.o h₁ hp hq hr hc hz hv hu ht) h₂ (h₃ h)

theorem weighted (ha : Available E T true)
    (hr : Ready g h z W) (hw : Standard W) (hs : Straight W) {r : Rule} (hh : r.Assumes W) :
    Executes T g h 1 (E.weight r) (z,W) (Found (r.Bad W)) := by
  obtain ⟨w,P,h₁,h₂,h₃⟩ := ha.weight rfl r
  exact Executes.first T (h₁ K g h z W hr.tiny hr.alphabet hr.low hw hs hh) h₂ (h₃ h)

theorem move (ha : Available E T true)
    {a b : K} (hr : Ready g h z W) (hw : Standard W)
    (hla : height g a ≤ h) (hlb : height g b ≤ h) (hn : ¬(a = 0 ∧ b = 0)) (k : Fin m) :
    ∃ t, Numeric.Good W k t ∧ Numeric.Detect t a b ∧
      Billed T g h 1 (run E.choose) (z,W,k,a,b) (t,Numeric.shift W k t) := by
  obtain ⟨w,P,h₁,h₂,h₃⟩ := ha.shift rfl
  obtain ⟨t,hs,ht,he⟩ := run_ok (W := W) (k := k) (a := a) (b := b)
    ⟨hr.low,trivial,hla,hlb⟩ hr.alphabet h₁ ha.grid hw hn
  exact ⟨t,hs,ht,Billed.first T he h₂ (h₃ h)⟩

end Available

end Rank2.Prime
