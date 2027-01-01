import FastLDMI.Tier.Stream.Report
import FastLDMI.Execution.Headers.Copy

/-! Read the inverse column out of the actual pair of arrays constructed during report preparation. Index casts change proofs only. -/

namespace FastLDMI.Emission
open LDMI Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq V]

structure Columns (V : Type) (m : ℕ) where
  rank : V → ℕ
  reverse : Fin m → V

def columns (r : Axis V) (l : List V) (h : l.length = r.len) :
    MM.Result (Columns V r.len) :=
  let a := Pulse.tab r (OrderTape.rank r l)
  let b := Pulse.vector l
  let c := Pulse.join a.val b.val
  ⟨⟨c.val.1,fun j => c.val.2 (Fin.cast h.symm j)⟩,a.time+1+(b.time+1+(c.time+1+1))⟩

theorem columns_exact (r : Axis V) (l : List V) (h : l.Perm r.indices) :
    let x := columns r l h.length_eq
    let z := OrderTape.arrays r l h
    (∀ i, x.value.rank i = (z.val i).val) ∧
    x.value.reverse = ⇑z.val.symm ∧ x.cost = z.time :=
  ⟨fun _ => rfl,rfl,rfl⟩

theorem columns_vector (r : Axis V) (l : List V) (h : l.length = r.len) (i : Fin r.len) :
    (columns r l h).value.reverse i =
      (Pulse.vector l).val (Fin.cast h.symm i) := rfl

def ordered (r : Axis V) (es : List (Traverse.Entry V K)) :
    MM.Result (Columns V r.len) :=
  let a := Tier.Stream.copy es
  let y := OrderTape.order r a.val
  let z := columns r y.val (OrderTape.bound r a.val le_rfl).1.length_eq
  ⟨z.value,a.time+1+(y.time+1+z.cost)⟩

theorem ordered_exact (r : Axis V) (es : List (Traverse.Entry V K)) :
    let x := ordered r es
    let z := Tier.Stream.order r es
    (∀ i, x.value.rank i = (z.val i).val) ∧
    x.value.reverse = ⇑z.val.symm ∧ x.cost = z.time :=
  ⟨fun _ => rfl,rfl,rfl⟩

variable [Field K]

theorem report_reverse (r : Axis V) (d : MM.Bank) (H : ℕ) (R : Matrix V V K)
    (es : List (Traverse.Entry V K)) :
    (ordered r es).value.reverse =
      ⇑(Tier.Stream.buildReport r d H R es).val.axis.symm := by
  simp only [Tier.Stream.buildReport,Pulse.bind_val,Pulse.ref_val]
  exact (ordered_exact r es).2.1

theorem report_cost (r : Axis V) (d : MM.Bank) (H : ℕ) (R : Matrix V V K)
    (es : List (Traverse.Entry V K)) :
    let e := (Tier.Stream.order r es).val
    let G := Tier.Stream.widthGrid es.length e R
    let p := Tier.Stream.process r e d H es G.val
    (Tier.Stream.buildReport r d H R es).time =
      (Pulse.vector es).time+1+((ordered r es).cost+1+(G.time+1+(p.time+1+1))) := by
  rw [(ordered_exact r es).2.2]
  rfl

end
end FastLDMI.Emission

/-! Build both the job array and the inverse column with explicit consecutive writes. A returned cursor gives the job count used by the clients. -/

namespace FastLDMI.Emission
open LDMI Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq V]

open Pulse.Consecutive

def pairedColumns (a : V → ℕ) (b : Filled V k) (h : k = m) :
    MM.Result (Columns V m) :=
  let c := Pulse.join a b.view
  let e := b.agrees.trans h
  ⟨⟨c.val.1,fun i => c.val.2 (Fin.cast e.symm i)⟩,c.time+1+1⟩

def dense (r : Axis V) (l : List V) (h : l.length = r.len) :
    MM.Result (Columns V r.len) :=
  let a := Pulse.tab r (OrderTape.rank r l)
  let b := Pulse.Consecutive.copy l
  let c := pairedColumns a.val b.value h
  ⟨c.value,a.time+1+(b.cost+1+c.cost)⟩

theorem dense_eq (r : Axis V) (l : List V) (h : l.length = r.len) :
    dense r l h = columns r l h := by
  unfold dense
  rw [Pulse.Consecutive.copy_eq]
  rfl

def stored (r : Axis V) (es : List (Traverse.Entry V K)) :
    MM.Result (Columns V r.len) :=
  let a := Tier.Stream.copy es
  let y := OrderTape.order r a.val
  let z := dense r y.val (OrderTape.bound r a.val le_rfl).1.length_eq
  ⟨z.value,a.time+1+(y.time+1+z.cost)⟩

theorem stored_eq (r : Axis V) (es : List (Traverse.Entry V K)) :
    stored r es = ordered r es := by
  simp only [stored,ordered,dense_eq]

/-- Two live handles after the first two calls of buildReport. -/
structure Sources (V K : Type) (m k : ℕ) where
  jobs : Filled (Traverse.Entry V K) k
  indices : Columns V m

def prepare (r : Axis V) (es : List (Traverse.Entry V K)) :
    MM.Result (Sources V K r.len es.length) :=
  let j := Pulse.Consecutive.copy es
  let a := stored r es
  ⟨⟨j.value,a.value⟩,j.cost+1+a.cost⟩

theorem prepare_eq (r : Axis V) (es : List (Traverse.Entry V K)) :
    prepare r es =
      ⟨⟨⟨es.length,rfl,(Pulse.vector es).val⟩,(ordered r es).value⟩,
        (Pulse.vector es).time+1+(ordered r es).cost⟩ := by
  simp only [prepare,Pulse.Consecutive.copy_eq,stored_eq]

variable [Field K]

theorem prepare_cost (r : Axis V) (d : MM.Bank) (H : ℕ) (R : Matrix V V K)
    (es : List (Traverse.Entry V K)) :
    let e := (Tier.Stream.order r es).val
    let G := Tier.Stream.widthGrid es.length e R
    let p := Tier.Stream.process r e d H es G.val
    (Tier.Stream.buildReport r d H R es).time =
      (prepare r es).cost+1+(G.time+1+(p.time+1+1)) := by
  rw [prepare_eq,report_cost]
  simp only [Nat.add_assoc]

end
end FastLDMI.Emission
