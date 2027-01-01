import FastLDMI.Blocking.Pipe.Scalar.SlotValue

/-! Package immutable driver inputs. Writing fresh memo arrays in the controller leaves these initial arrays reusable. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

structure Seed (I X K : Type) where
  nextLive : Finset I
  ordinary : Finset I
  desk : Physical I X K
  book : CacheBook I X K
  receipts : X → Option I

def Seed.expected (w : Zone I X K) (μ : List X) : Seed I X K :=
  ⟨w.live \ w.H,w.T,prepared w μ, CacheBook.start w,invoice w.plan w.T⟩

def seedFor (μ : List X) :=
  let L := invoke (omitCode K w.dia) (w.live,w.H)
  let T := invoke (omitCode K w.dia) (w.live,w.sources)
  let s := Slot.seed w
  let t := Slot.asTape s.value μ
  let y := Slot.asCold s.value
  let d : Physical I X K := ((∅,.idle w.plan.base t),(y,[]))
  let o := (Slot.asBook s.value,y)
  let v : Seed I X K := ⟨L.value,T.value,d,o,Slot.asBill s.value⟩
  MM.Result.mk v (callWith 2+L.cost+callWith 2+T.cost+callWith 1+s.cost+
    fields 7+2*formNode 4+formNode 2+3*pair2+pair2+formNode 5+produce 1)

theorem seedFor_value (o : Function.Injective w.plan.ord) (μ : List X) :
    (seedFor w μ).value = Seed.expected w μ := by
  simp only [seedFor,Slot.asTape,Slot.book_eq w o,Slot.cold_eq w o,Slot.listed_eq w o,
    Slot.bill_eq w o,invoke_value]
  rfl

theorem seedFor_cost (μ : List X) : (seedFor w μ).cost ≤ 340*w.size := by
  have a := Slot.seed_cost w
  have t := w.row_bound
  have h := invoke_time (omitCode K w.dia) (w.live,w.H)
  have k := invoke_time (omitCode K w.dia) (w.live,w.sources)
  simp only [seedFor];scalar_charges

def expectedLine (μ : List X) : Finset I → List (Finset I) → List (Seed I X K)
  | _,[] => []
  | L,H::hs =>
    Seed.expected ((w.atLive L).slab H) μ :: expectedLine μ (L \ H) hs

def seedLine (μ : List X) : Finset I → List (Finset I) → MM.Result (List (Seed I X K))
  | _,[] => ⟨[],test1+produce 1⟩
  | L,H::hs =>
    let v := (w.atLive L).slab H
    let s := seedFor v μ
    let t := seedLine μ s.value.nextLive hs
    ⟨s.value::t.value,readNode 2+formNode 8+callWith 2+s.cost+fetch1+callWith 4+t.cost+
      push1+7*formNode 4+produce 1⟩

theorem seedLine_value (o : Function.Injective w.plan.ord) (μ : List X)
    (L : Finset I) (hs : List (Finset I)) :
    (seedLine w μ L hs).value = expectedLine w μ L hs := by
  induction hs generalizing L with
  | nil => rfl
  | cons H hs ih =>
    rw [seedLine,expectedLine,seedFor_value ((w.atLive L).slab H) o]
    exact congrArg (List.cons _) (ih (L \ H))

theorem seedLine_cost (μ : List X) (L : Finset I) (hs : List (Finset I)) :
    (seedLine w μ L hs).cost ≤ hs.length*(480*w.size)+4 := by
  induction hs generalizing L with
  | nil => simp only [seedLine];scalar_charges
  | cons H hs ih =>
    have k := seedFor_cost ((w.atLive L).slab H) μ
    change _ ≤ 340*w.size at k
    have p := w.positive
    specialize ih (seedFor ((w.atLive L).slab H) μ).value.nextLive
    simp only [seedLine,List.length_cons,Nat.add_mul,one_mul]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
