import FastLDMI.Blocking.Pipe.Scalar.SplitMark

/-! Use the diagonal reader for a pending lane before prefetching. -/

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

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
def walkMark : Program w 1480 (fun z : ProbeRow I X K =>
    pickOut (w.plan.deck z.1 z.2.1) z.1.book
      (weak w.plan w.matrix z.2.2.1 (z.2.2.2.headD none))) := by
  let s := (Program.arg w (ProbeRow I X K)).first
  let i := Program.right w (ProbeRow I X K) I
  let q := (s.fst I).replace i.root.ord
  refine (Program.cap (Program.opt (probeRow w) (Program.no w _ _) (i.pair q).yes)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z
  unfold pickOut
  dsimp only [id_eq]
  split <;> rename_i eq <;> first | rfl | (rw [eq] <;> rfl)

def strokeWork (ps : Pl) : Cu → MM.Result (List St)
  | .start q m => startMark w q m
  | .bottom q m => screenMark w m q.face
  | .branch q m k => splitMark w q m k q.face
  | .flat _ m a b =>
    let t := (collectFlat w).run (m,a,b)
    ⟨[.flat a b t.value],callWith 3+t.cost+formNode 3+push1+produce 1⟩
  | .walk _ m _ e _ x _ =>
    let t := (walkMark w).run (m,e,x,ps)
    ⟨[.descend e t.value],callWith 4+t.cost+formNode 2+push1+produce 1⟩
  | _ => ⟨[],formNode 0+produce 1⟩

theorem strokeWork_value (ps : Pl) (src : Cu) :
    (strokeWork w ps src).value = paidStroke w ps src := by
  cases src <;> simp only [strokeWork,paidStroke,giveOut,Program.value,
    screenMark_value,splitMark_value,startMark_value]

theorem strokeWork_cost (ps : Pl) (src : Cu) :
    (strokeWork w ps src).cost ≤ 4210*w.size := by
  have p := w.positive
  cases src with
  | start q m => exact (startMark_cost w q m).trans (by omega)
  | bottom q m => exact (screenMark_cost w m q.face).trans (by omega)
  | branch q m k => exact (splitMark_cost w q m k q.face).trans (by omega)
  | flat _ m a b =>
    have h := (collectFlat w).run_time (m,a,b)
    simp only [strokeWork];scalar_charges
  | walk _ m _ e _ x _ =>
    have h := (walkMark w).run_time (m,e,x,ps)
    simp only [strokeWork];scalar_charges
  | _ => simp only [strokeWork];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
