import FastLDMI.Audit.ChoiceErase.Chain

/-! # Routing the computed address and label arrays into the actual scatter

This proof is parametric in the matrix and live set. The whole installer,
including the number of elementary writes charged to each table, works both
for the initial setup and for installations with delayed numerical rows. -/

namespace FastLDMI.Audit.ChoiceErase
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
  Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open Control Setup
noncomputable section
set_option synthInstance.maxSize 2200
variable {I K : Type} [LinearOrder I] [Field K] [Fintype I] [DecidableEq K]
    {o : Arms.Dag.Order I} {A : I → I → K} {S L : Finset I} {φ : I → I}
    {width depth cap : ℕ} {mode : Bool}
local notation "Nrows" => Fintype.card I

def wired (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (cap : ℕ) (mode : Bool)
    (ids : I → Bank.Label Nrows cap)
    (copies : Bank.Label Nrows cap → Bank.Label Nrows cap) :
    Zone I (Bank.Label Nrows cap) K :=
  ⟨⟨o,Bank.order _ _,∅,φ,ids⟩,L,S,∅,A,.resident,mode,
    ⟨copies,Bank.numbers _ _⟩,Bank.stampAt _ _,serial_stable _ _,stamp_stable _ _⟩

omit [DecidableEq K] in
theorem wired_eq (h : DenseRow o) :
    wired o A S L φ cap mode (Setup.rows o h cap).value
      (fun i => ((Setup.labels Nrows cap).value i).2.1) = zone o A S L φ cap mode := by
  simp only [Setup.rows_value o h cap φ,Setup.labels_value]
  rfl

/-- The inputs to the scatter pass really are the outputs of the earlier
address computation, label generation, set subtraction, and band preparation. -/
def Written (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap : ℕ) (mode : Bool)
    (out : MM.Result (Kit I K cap)) : Prop :=
  let y := Setup.labels Nrows cap
  let r := Setup.rows o h cap
  let a := slotNames Nrows cap
  let z := emptySet K o
  let x := invoke (blankRow K o.axis) ()
  let i := invoke (identityTable K (Bank.order Nrows cap).axis) ()
  let t := invoke (omitCode K o.axis) (L,S)
  let b := prepareBands K o t.value width depth
  let w := wired o A S L φ cap mode r.value (fun j => (y.value j).2.1)
  ∃ v, FreshLine w a.value L b.value v ∧
    out = ⟨⟨y.value,r.value,a.value,z.value,x.value,i.value,b.value,v.value⟩,
      bootOps+y.cost+r.cost+a.cost+z.cost+x.cost+i.cost+t.cost+b.cost+v.cost⟩

theorem written_iff (h : DenseRow o) (out : MM.Result (Kit I K cap)) :
    Written o h A S L φ width depth cap mode out ↔
      out = Setup.compile o h A S L φ width depth cap mode := by
  simp only [Written,wired_eq h,fresh_iff]
  constructor
  · rintro ⟨v,rfl,t⟩
    exact t
  intro t
  exact ⟨_,rfl,t⟩

theorem written_lower (h : DenseRow o) (out : MM.Result (Kit I K cap))
    (p : Written o h A S L φ width depth cap mode out) :
    out.value.masks.length * (((Bank.order Nrows cap).axis.len + o.axis.len)*7) ≤
      out.cost := by
  have e := (written_iff h _).mp p
  subst out
  let y := Setup.labels Nrows cap
  let r := Setup.rows o h cap
  let a := slotNames Nrows cap
  let z := emptySet K o
  let x := invoke (blankRow K o.axis) ()
  let i := invoke (identityTable K (Bank.order Nrows cap).axis) ()
  let t := invoke (omitCode K o.axis) (L,S)
  let b := prepareBands K o t.value width depth
  let w := zone o A S L φ cap mode
  let before := bootOps+y.cost+r.cost+a.cost+z.cost+x.cost+i.cost+t.cost+b.cost
  exact le_trans (line_writes w a.value L b.value) (Nat.le_add_left _ before)

open Blocking.Tree BandInput BandInput.Swift
variable {V W D : Type} {d : Curve.Sizes} {z : BandInput d V W D K}
    {y : BandInput.Prepared d D K}

/-- Both the all-rows initialization and the upper bound concern the same
result, whose individual seeds provide the exact inverse and message polls. -/
theorem installed_tables (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    let o := numericOrder d.capacity
    let b := Fuel.store d.capacity
    let r := installation z y
    let w := preparedZone z y
    let q := slotRoom h short
    Written o (numericOrder_dense d.capacity) z.raw z.sources y.live y.color
      d.side d.levels b true r ∧
    d.levels * ((w.dex.len + w.dia.len)*7) ≤ r.cost ∧
    r.cost ≤ (d.levels+1)*(800*memoryWidth d.capacity b) ∧
    ∀ v ∈ r.value.seeds, ∃ L H, ByLookup ((w.atLive L).slab H) q r.value.names v := by
  dsimp only
  have w : Written _ (numericOrder_dense d.capacity) z.raw z.sources y.live y.color
      d.side d.levels (Fuel.store d.capacity) true (installation z y) := (written_iff ..).mpr rfl
  refine ⟨w,?_,paid_lookups h short a⟩
  have g := written_lower _ _ w
  rw [masks a,tiled] at g
  exact g

/-- Both the zero row and the neutral table are paid setup outputs. A row
entry means the input row handle or this one shared zero handle. Likewise,
the initial mask field is a shared empty handle; no fiber is expanded. -/
theorem installed_handles (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    let r := (installation z y).value
    ∀ v ∈ r.seeds,
      v.book.1.val = pull v.book.2 z.raw (fun _ => r.zero) ∧
      v.book.1.key = pull v.book.2 (r.ord ∘ y.color) r.neutral ∧
      v.book.1.mask = (fun _ => r.clear) := by
  dsimp only
  intro v e
  obtain ⟨L,H,g⟩ := (paid_lookups h short a).2 v e
  rw [BandInput.Swift.installed z y,g.table,g.table,g.installed.keys]
  exact ⟨rfl,rfl,rfl⟩

end
end FastLDMI.Audit.ChoiceErase
