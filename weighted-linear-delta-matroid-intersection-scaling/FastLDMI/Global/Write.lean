import FastLDMI.Global.Trace

/-! # Elementary reads, writes and the price vector -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

/-- One reference write for every field, and one for the resulting record. -/
def commit (r : Runtime T I K W) := do
  let A ← ref r.seed
  let b ← ref r.digits
  let D ← ref r.grid
  let x ← ref r.mem
  let phase ← ref r.phase
  let extra ← ref r.extra
  let scratch ← ref r.scratch
  ref (Runtime.mk A b D x phase extra scratch)

theorem committed (r : Runtime T I K W) : calcOn (commit r) r 15 := ⟨rfl,rfl⟩

def blank (x : Memory T I K) : Memory T I K :=
  {x with snap.bank := .empty}

def blankOut (x : Memory T I K) := do
  let l ← ref x.active
  let p ← ref x.price
  let m ← ref x.marks
  let t ← ref x.snap
  let y ← ref t.saved
  let b ← ref (Bin.empty (V:=Axes T I) (K:=K))
  let U ← ref t.tree
  let f ← ref (Tier.Install.Snapshot.mk y b U)
  ref (Memory.mk l p m f)

theorem blank_display (h : Actual A α y f) (c : Clean f) :
    blank (display y f) = display y (Panel.ordinary y f.tree) := by
  rw [Lower.ordinary_memory h c]
  rfl

def addPrice (a : Axis T) (u δ : T → ℤ) :=
  tab a fun i => do
    let x ← Pulse.read u i
    let y ← Pulse.read δ i
    intAdd x y

theorem addPrice_le (a : Axis T) (u δ : T → ℤ) :
    (addPrice a u δ).time ≤ 4 + a.len*15 :=
  tab_le (n:=11) a fun _ => le_rfl

def moved (x : Memory T I K) (δ : T → ℤ) (U : Store (Axes T I) K) (keep : Bool) :
    Memory T I K :=
  ⟨x.active,(fun i => x.price i + δ i),x.marks,
    ⟨x.snap.saved,if keep then x.snap.bank else .empty,U⟩⟩

theorem moved_empty (h : Actual A α y f) (c : Clean f) :
    moved (display y f) δ U false =
    display (y.raise δ) (Panel.ordinary (y.raise δ) U) := by
  have w := congrArg Tier.Install.Snapshot.saved (Lower.ordinary_memory h c)
  change Tier.exposed y.origin = f.saved at w
  unfold moved display Panel.ordinary
  rw [show (y.raise δ).origin = y.origin from rfl,w]
  rfl

theorem moved_kept (y : Face T I K) (f : Tier.Install.Snapshot T I K)
    (δ : T → ℤ) (U : Store (Axes T I) K) :
    moved (display y f) δ U true = display (y.raise δ) {f with tree := U} := rfl

/-- A new terminal price is computed for every slot by two reads and an addition.
The directory for a marked low period is retained. -/
def moveMem (a : Axis T) (x : Memory T I K) (δ : T → ℤ)
    (U : Store (Axes T I) K) (keep : Bool) := do
  let l ← ref x.active
  let p ← ref x.price
  let m ← ref x.marks
  let t ← ref x.snap
  let y ← ref t.saved
  let b ← test keep (fun _ => ref t.bank) (fun _ => ref .empty)
  let f ← ref (Tier.Install.Snapshot.mk y b U)
  let u ← addPrice a p δ
  ref (Memory.mk l u m f)

theorem moveMem_val (a : Axis T) (x : Memory T I K) (δ : T → ℤ)
    (U : Store (Axes T I) K) (keep : Bool) :
    (moveMem a x δ U keep).val = moved x δ U keep := by cases keep <;> rfl

theorem moveMem_le (a : Axis T) (x : Memory T I K) (δ : T → ℤ)
    (U : Store (Axes T I) K) (keep : Bool) :
    (moveMem a x δ U keep).time ≤ 22+a.len*15 := by
  have b := addPrice_le a x.price δ
  simp only [moveMem,bind_time,ref_val,ref_time,test_time,ite_self]
  omega

def output (r : Runtime T I K W) (x : Memory T I K) := {r with mem := x}

def cached (r : Runtime T I K W) (x : Memory T I K) (z : Zone) :=
  {r with mem := x,phase := some z}

def report (r : Runtime T I K W) (p : Packet T I K) :=
  {r with mem := p.1,extra := some p.2}

def writeReport (r : Runtime T I K W) (p : Packet T I K) := do
  let m ← Pulse.fst p
  let e ← Pulse.snd p
  let s ← ref (some e)
  commit {r with mem := m,extra := s}

def putAnswer (r : Runtime T I K W) (w : W → ℕ) := {r with scratch := some w}

def writeAnswer (r : Runtime T I K W) (w : W → ℕ) := do
  let t ← ref (some w)
  commit {r with scratch := t}

def cleared (r : Runtime T I K W) (x : Memory T I K) :=
  {r with mem := x,phase := none,extra := none}

def changedTo (r : Runtime T I K W) (δ : T → ℤ) (keep : Bool) (j : Moved T I K W) :=
  {r with mem := moved r.mem δ j.1 keep,grid := j.2}

def writeMove (a : Axis T) (r : Runtime T I K W) (δ : T → ℤ) (keep : Bool)
    (j : Moved T I K W) := do
  let U ← Pulse.fst j
  let D ← Pulse.snd j
  let x ← moveMem a r.mem δ U keep
  commit {r with mem := x,grid := D}

def lifted (r : Runtime T I K W) (δ : T → ℤ) (j : Moved T I K W × Square T I K)
    (Z : Mat (Axes T I) K) (w : Cargo T I K) :=
  {changedTo r δ false j.1 with extra := some ((j.2,Z),w)}

def writeLift (a : Axis T) (r : Runtime T I K W) (δ : T → ℤ)
    (p : Rack T I K) (e : Extra T I K) (j : Moved T I K W × Square T I K) := do
  let h ← Pulse.fst j
  let G ← Pulse.snd j
  let u ← Pulse.fst h
  let D ← Pulse.snd h
  let x ← moveMem a r.mem δ u false
  let b ← ref r.mem
  let l ← ref b.active
  let w ← Pulse.snd e
  let z ← Pulse.fst e
  let Z ← Pulse.snd z
  let C ← p.update l u w
  let g ← Pulse.join G Z
  let pair ← Pulse.join g C
  let t ← ref (some pair)
  commit {r with mem := x,grid := D,extra := t}

end
end FastLDMI.Global
