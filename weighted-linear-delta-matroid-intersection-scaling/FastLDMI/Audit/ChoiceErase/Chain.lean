import FastLDMI.Audit.ChoiceErase.Use

/-! # Composition over the entire initial list of stages

`FreshLine` quantifies independently over prior contents at each allocation.
The quantification is a noninterference property, not a runtime input:
every value of a slot is written before it can affect the output. -/

namespace FastLDMI.Audit.ChoiceErase
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
  Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open Control
noncomputable section

variable {I X K : Type} [LinearOrder X] [Field K]

theorem clear_writes (xs : List X) :
    xs.length * 7 ≤ (Slot.clear (I:=I) (K:=K) xs).cost := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    simp only [Slot.clear,List.length_cons,storeFields,store1]
    omega

variable [LinearOrder I] (w : Zone I X K)

theorem install_writes (m : X → Slot I X K) (xs : List I) :
    xs.length * 7 ≤ (Slot.install w m xs).cost := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    simp only [Slot.install,List.length_cons,storeFields,store1]
    omega

theorem slot_writes :
    (w.dex.len + w.dia.len)*7 ≤ (Slot.seed w).cost := by
  have x := clear_writes (I:=I) (K:=K) w.dex.indices
  have y := install_writes w (Slot.clear w.dex.indices).value w.dia.indices
  simp only [Slot.seed,Axis.len]
  omega

variable [Fintype I] [Fintype X] [DecidableEq K]

theorem seed_writes (μ : List X) :
    (w.dex.len + w.dia.len)*7 ≤ (seedFor w μ).cost := by
  have := slot_writes w
  simp only [seedFor]
  omega

theorem line_writes (μ : List X) (L : Finset I) (hs : List (Finset I)) :
    hs.length * ((w.dex.len + w.dia.len)*7) ≤ (seedLine w μ L hs).cost := by
  induction hs generalizing L with
  | nil => simp
  | cons H hs ih =>
    have a := seed_writes ((w.atLive L).slab H) μ
    change (w.dex.len + w.dia.len)*7 ≤ _ at a
    specialize ih (seedFor ((w.atLive L).slab H) μ).value.nextLive
    simp only [seedLine,List.length_cons,Nat.add_mul,one_mul] at ih ⊢
    omega

/-- The suffix starts at the actual `nextLive` returned by the first, paid
initialization. Its result and cost are connected by the very same witness. -/
def FreshLine (μ : List X) :
    Finset I → List (Finset I) → MM.Result (List (Seed I X K)) → Prop
  | _,[],r => r = ⟨[],test1+produce 1⟩
  | L,H::hs,r => ∀ old : X → Slot I X K,
    let s := initializeFrom ((w.atLive L).slab H) μ old
    ∃ t, FreshLine μ s.value.nextLive hs t ∧
      r = ⟨s.value::t.value,readNode 2+formNode 8+callWith 2+s.cost+fetch1+callWith 4+t.cost+
        push1+7*formNode 4+produce 1⟩

theorem fresh_iff (μ : List X) (L : Finset I) (hs : List (Finset I))
    (r : MM.Result (List (Seed I X K))) :
    FreshLine w μ L hs r ↔ r = seedLine w μ L hs := by
  induction hs generalizing L r with
  | nil => rfl
  | cons H hs ih =>
    rw [FreshLine,seedLine]
    simp only [initializeFrom_eq,ih]
    constructor
    · intro h
      obtain ⟨t,rfl,e⟩ := h Slot.blank
      exact e
    intro h _
    exact ⟨_,rfl,h⟩

/-- A single physical installation has all the charged writes, admits the
stronger fresh-allocation specification, and implements all installed queries.
There is no assumption that the input covers all slots or all rows. -/
theorem line_certified (o : Function.Injective w.plan.ord) (q : Lite.Room w.plan.slot)
    (μ : List X) (L : Finset I) (hs : List (Finset I)) :
    let r := seedLine w μ L hs
    FreshLine w μ L hs r ∧
    hs.length * ((w.dex.len + w.dia.len)*7) ≤ r.cost ∧
    r.cost ≤ hs.length*(480*w.size)+4 ∧
    ∀ v ∈ r.value, ∃ A H, ByLookup ((w.atLive A).slab H) q μ v := by
  refine ⟨(fresh_iff ..).mpr rfl,line_writes ..,seedLine_cost ..,?_⟩
  intro v e
  rw [seedLine_value w o] at e
  exact all_lookups o (Lite.Supplied.complete w q μ L hs) e

end
end FastLDMI.Audit.ChoiceErase
