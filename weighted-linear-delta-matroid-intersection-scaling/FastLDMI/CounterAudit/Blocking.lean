import FastLDMI.CounterAudit.Slots
import FastLDMI.Blocking.ProperRun
import FastLDMI.Blocking.ChipOps

/-! Four steps convert a signed scalar to a loop count in either sparse instruction family. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Blocking
variable [Field K] [DecidableEq K] {n d : ℕ}

theorem leaf (K : Type) [Field K] [DecidableEq K] (n : ℕ) (x : ℤ) :
    let p := Sparse.Leaf.run (K := K) (n := n) .scalar x
    (clip x).Emits p.value p.cost :=
  clip_ok x

theorem wire (K : Type) [Field K] [DecidableEq K] (x : ℤ) :
    let p := Emit.Wire.run (K := K) (.atom .nat) x
    (clip x).Emits p.value p.cost :=
  clip_ok x

/-- Load the stage height, retag it as a signed quantity,
load the price and take their difference. -/
def remaining (h : ℕ) (price : ℤ) : Evaluation ℕ :=
  let a := clip ((h : ℤ)-price)
  ⟨a.value,[.load,.index,.load,.arithmetic] ++ a.events⟩

theorem remaining_ok (h : ℕ) (price : ℤ) :
    (remaining h price).Emits ((h : ℤ)-price).toNat 8 := ⟨(clip_ok _).1,rfl⟩

def layers (u : Layers.Input K n d) : Result (Layers.Book K n d) :=
  let p := Sparse.lookup u.g u.o
  let z := remaining u.h p.value
  let r := Layers.loop u p.value z.value
  ⟨r.value,2+p.cost+z.events.length+3+r.cost⟩

theorem layers_ok (u : Layers.Input K n d) : layers u = Layers.solve u := by
  unfold layers
  simp only [(remaining_ok _ _).1,(remaining_ok _ _).2]
  unfold Layers.solve
  dsimp only

open HI
variable [DecidableEq T] [DecidableEq I] [DecidableEq R] {w : ℕ}

/-- Twelve arguments to build, including the doubled time.
The next call reuses the equivalence and receives the returned table
and the converted count. The latter two arguments are in registers. -/
def shell (axis : Axis (HI.V T I R)) (e : HI.V T I R ≃ Fin w) (ss bb : List (HI.V T I R))
    (M : Mat (HI.V T I R) K) (time h : ℤ) (f : HI.V T I R → ℤ) (x : HI.V T I R)
    (C : Finset (HI.V T I R)) (s : HI.V T I R → ℕ) (L : HI.V T I R → Regions.Packet T I R K) :
    Result (Regions.Packet T I R K) :=
  let z := Regions.build axis e ss bb M (2*time) h f x C s L
  let k := clip time
  let y := Regions.sweep e z.value.2 k.value
  ⟨y.value,1+12+z.cost+2+k.events.length+y.cost⟩

theorem shell_ok (axis : Axis (HI.V T I R)) (e : HI.V T I R ≃ Fin w) (ss bb : List (HI.V T I R))
    (M : Mat (HI.V T I R) K) (time h : ℤ) (f : HI.V T I R → ℤ) (x : HI.V T I R)
    (C : Finset (HI.V T I R)) (s : HI.V T I R → ℕ) (L : HI.V T I R → Regions.Packet T I R K) :
    shell axis e ss bb M time h f x C s L =
      Regions.proper axis e ss bb M time h f x C s L := by
  simp only [shell,Regions.proper,(clip_ok time).1,(clip_ok time).2]

end
end FastLDMI.CounterAudit
