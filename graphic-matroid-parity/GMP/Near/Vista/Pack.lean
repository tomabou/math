import GMP.Near.Vista.Address

/-!
# A fixed comparison predicate for a representative

Four groups of 32 strict comparisons give contacts of the two low
vectors against the two high faces. One more comparison tests the
guard. Two cuts for each high shell detect equality of the shell
numbers. Rows that fail the guard or collide with a selected shell
are offered provisionally to the color and deletion checks.
-/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


def channels : ℕ := 133

def axis (x : Side × ℕ) :=
  let t := x.2
  if t < 128 then
    let r := if t%64 < 32 then x.1.2.2.1 else x.1.2.2.2
    Filter.coordinate r (t%32)
  else if t = 128 then x.1.1.toNat else x.1.2.1

def cut (x : Upper × ℕ) :=
  let t := x.2
  if t < 128 then
    let v := if t < 64 then x.1.1.2.2 else x.1.2.2.2
    Filter.threshold (false,v) (t%32)
  else if t = 128 then 1
  else if t < 131 then x.1.1.2.1+(t-129)
  else x.1.2.2.1+(t-131)

def intersects (x : Side × Side) :=
  x.2.1 && decide (0 < x.2.2.1) && decide (x.1.2.1 = x.2.2.1)

def add (x y : Bool) := if x then !y else y

def estimate (x : Side × Side) :=
  let a := Filter.raw (x.1.2.2.1,false,x.2.2.2)
  let b := Filter.raw (x.1.2.2.2,false,x.2.2.2)
  x.2.1 && add a b

def score (x : Side × Upper) :=
  add (estimate (x.1,x.2.1)) (estimate (x.1,x.2.2))

def surplus (x : Side × Upper) :=
  !x.1.1 || intersects (x.1,x.2.1) || intersects (x.1,x.2.2)

def test (x : Side × Upper) := surplus x || score x

def axisCode : Formula Bit axis := by fixed_formula
def cutCode : Formula Bit cut := by fixed_formula
def estimateCode : Formula Bit estimate := by fixed_formula [Filter.rawFormula]
def scoreCode : Formula Bit score := by fixed_formula [estimateCode]
def testCode : Formula Bit test := by fixed_formula [scoreCode]

end GMP.Near.Vista

/-! # Agreement on all 133 cuts forces identical decisions -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


def Aligned (u v : Side) (y : Upper) :=
  ∀ j < channels, axis (u,j) < cut (y,j) ↔ axis (v,j) < cut (y,j)

variable {u v : Side} {y : Upper}

theorem Aligned.block0 (h : Aligned u v y) :
    Filter.Aligned (false,y.1.2.2) u.2.2.1 v.2.2.1 := by
  intro j hj
  have z := h j (by unfold channels; omega)
  simpa only [axis,cut,ite_eq_left (by omega : j < 128),
    ite_eq_left (by omega : j%64 < 32),ite_eq_left (by omega : j < 64),
    show j%32 = j by omega] using z

theorem Aligned.block1 (h : Aligned u v y) :
    Filter.Aligned (false,y.1.2.2) u.2.2.2 v.2.2.2 := by
  intro j hj
  have z := h (32+j) (by unfold channels; omega)
  simpa only [axis,cut,ite_eq_left (by omega : (32+j) < 128),
    ite_eq_right (by omega : ¬(32+j)%64 < 32),ite_eq_left (by omega : (32+j) < 64),
    show (32+j)%32 = j by omega] using z

theorem Aligned.block2 (h : Aligned u v y) :
    Filter.Aligned (false,y.2.2.2) u.2.2.1 v.2.2.1 := by
  intro j hj
  have z := h (64+j) (by unfold channels; omega)
  simpa only [axis,cut,ite_eq_left (by omega : (64+j) < 128),
    ite_eq_left (by omega : (64+j)%64 < 32),ite_eq_right (by omega : ¬(64+j) < 64),
    show (64+j)%32 = j by omega] using z

theorem Aligned.block3 (h : Aligned u v y) :
    Filter.Aligned (false,y.2.2.2) u.2.2.2 v.2.2.2 := by
  intro j hj
  have z := h (96+j) (by unfold channels; omega)
  simpa only [axis,cut,ite_eq_left (by omega : (96+j) < 128),
    ite_eq_right (by omega : ¬(96+j)%64 < 32),ite_eq_right (by omega : ¬(96+j) < 64),
    show (96+j)%32 = j by omega] using z

theorem Aligned.guards (h : Aligned u v y) : u.1 = v.1 := by
  have z : u.1.toNat < 1 ↔ v.1.toNat < 1 := h 128 (by decide)
  cases x : u.1 <;> cases w : v.1 <;> simp [x,w] at z ⊢

theorem Aligned.common (h : Aligned u v y) :
    (u.2.1 = y.1.2.1 ↔ v.2.1 = y.1.2.1) ∧ (u.2.1 = y.2.2.1 ↔ v.2.1 = y.2.2.1) := by
  have z : u.2.1 < y.1.2.1 ↔ v.2.1 < y.1.2.1 := by simpa [axis,cut] using h 129 (by decide)
  have w : u.2.1 < y.1.2.1+1 ↔ v.2.1 < y.1.2.1+1 := by simpa [axis,cut] using h 130 (by decide)
  have p : u.2.1 < y.2.2.1 ↔ v.2.1 < y.2.2.1 := by simpa [axis,cut] using h 131 (by decide)
  have q : u.2.1 < y.2.2.1+1 ↔ v.2.1 < y.2.2.1+1 := by simpa [axis,cut] using h 132 (by decide)
  omega

theorem Aligned.same (h : Aligned u v y) : test (u,y) = test (v,y) := by
  simp only [test,surplus,intersects,score,estimate,h.guards,h.common.1,h.common.2,
    h.block0.same,h.block1.same,h.block2.same,h.block3.same]

end GMP.Near.Vista

/-! # A concrete checked comparison pack for the representative engine -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


namespace Inputs

variable (i : Inputs E F) (tr : Thick.Transparent F)

def axisValue (z : Filter.Axis E) := axis (i.low (z.1,z.2.2.2.1),z.2.1)
def cutValue (z : Filter.Cut E) := cut (i.upper z.1,z.2.1)
def testValue (z : Filter.Probe E) := test (i.low (z.1,z.2.1.2.1),i.upper z.1)

def doAxis : Script (fun z => Budget i z.1) 1 i.axisValue := by
  let r := Script.pick (q := Budget i) (Focus.first E (ℕ × Bins.Row)) (i.lowCode tr)
    (u := fun z => z.2.2.2.1) .index (by certify_cost)
  exact r.after (Formula.focus (.pair (.snd .arg) (.fst (.snd (.fst .arg)))) axisCode)

def doCut : Script (fun z => Budget i z.1) 2 i.cutValue := by
  let r := Script.focus (Focus.first E (ℕ × ℕ × Aggregate.Choice × Short.Columns))
    (i.upperCode tr)
  exact r.after (Formula.focus (.pair (.snd .arg) (.fst (.snd (.fst .arg)))) cutCode)

def doTest : Script (fun z => Budget i z.1) 3 i.testValue := by
  let v := Focus.first E (Bins.Row × Aggregate.Choice × Short.Columns)
  let r := Script.pick (q := Budget i) v (i.lowCode tr)
    (u := fun z => z.2.1.2.1) .index (by certify_cost)
  let s := Script.focus v (i.upperCode tr)
  exact (r.pair s).after (Formula.focus (.snd .arg) testCode)

def pack : Filter.Pack E :=
  ⟨channels,(i.doAxis tr).run,(i.doAxis tr).checked,(i.doCut tr).run,(i.doCut tr).checked,
    (i.doTest tr).run,(i.doTest tr).checked⟩

end Inputs

variable {i : Inputs E F} {tr : Thick.Transparent F} {C H : ℕ}

structure Tariff (i : Inputs E F) (tr : Thick.Transparent F) (C : ℕ) : Prop where
  axis : ∀ v H, Budget i v.1 H → let p := ((i.pack tr).axis v)
    p.1 = i.axisValue v ∧ p.2 ≤ C+3*H
  cuts : ∀ v H, Budget i v.1 H → let p := ((i.pack tr).cut v)
    p.1 = i.cutValue v ∧ p.2 ≤ C+3*H
  test : ∀ v H, Budget i v.1 H → let p := ((i.pack tr).test v)
    p.1 = i.testValue v ∧ p.2 ≤ C+3*H

theorem Inputs.tariff (i : Inputs E F) (tr : Thick.Transparent F) : ∃ C : ℕ, Tariff i tr C := by
  obtain ⟨A,a⟩ := (i.doAxis tr).time
  obtain ⟨B,b⟩ := (i.doCut tr).time
  obtain ⟨C,c⟩ := (i.doTest tr).time
  refine ⟨A+B+C,?_,?_,?_⟩
  · intro v H h
    exact ⟨(i.doAxis tr).value v,(a v H h).trans (by omega)⟩
  · intro v H h
    exact ⟨(i.doCut tr).value v,(b v H h).trans (by omega)⟩
  intro v H h
  exact ⟨(i.doTest tr).value v,(c v H h).trans (by omega)⟩

end GMP.Near.Vista
