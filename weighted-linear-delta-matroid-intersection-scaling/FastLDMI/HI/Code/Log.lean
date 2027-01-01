import FastLDMI.HI.Code.Issue

/-!
# Ledger updates and clock ticks

The zones of old records are held by reference. Each publication
closes the swallowed heads by scanning the names of previous records
and writes one new zone. A clock tick reads only the live flags and
old lengths.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum Ledger

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "D" => Board T I R K
local notation "S" => Session T I R K
local notation "L" => LogItem W

def tickCell :
    Cell z K (fun p : S × L => advance p.2) 100 := by
  let a := Cell.right z K S L
  let live := a.use .live
  let inc := (live.use .test).branch (.op .oneNat) (.op .zNat)
  let price := (a.use .weight).binary inc .plus
  let r := (a.use .name).pair ((a.use .zone).pair (live.pair price))
  exact (r.use .makeLog).cap (m := 100) (of_decide_eq_true rfl)

def clock : Plan z K (fun s : S => s.clock) (fun s => 200*(1+s.log.length)) := by
  let s := Cell.input z K S
  let log := (s.use .log).plan.map (tickCell z K)
  let next := (s.use .round).binary (.op .oneNat) .plus
  let date := next.pair (.op .zNat)
  let out := (s.use .board).plan.pair (log.pair date.plan)
  apply (out.use .makeSession).cap
  intro x
  simp only [Atom.ticks,id_eq]
  omega

abbrev Notice (T I R K : Type) :=
  Session T I R K × Board T I R K × V T I R × V T I R × Finset (V T I R)

local notation "P" => Notice T I R K

def closeCell :
    Cell z K (fun p : P × L => close p.1.2.2.2.2 p.2) 100 := by
  let a := Cell.left z K P L
  let x := Cell.right z K P L
  let H := a.snd.snd.snd.snd
  let name := x.use .name
  let live := (H.hasV name).branch (.op .no) (x.use .live)
  let r := name.pair ((x.use .zone).pair (live.pair (x.use .weight)))
  exact (r.use .makeLog).cap (m := 100) (of_decide_eq_true rfl)

def publish : Plan z K (fun x : P => x.1.publish x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun x => 500*(N+x.1.log.length)) := by
  let p := Cell.input z K P
  let s := p.fst
  let b := p.snd.fst
  let u := p.snd.snd.fst
  let e := p.snd.snd.snd.fst
  let h := p.snd.snd.snd.snd
  let old := (s.use .log).plan.map (closeCell z K)
  let zone := h.plan.erase e.plan .vertex
  let price := (Cell.op (A := P) (z := z) (K := K) .yes).pair (.op .zNat)
  let r := (e.plan.pair (zone.pair price.plan)).use .makeLog
  let log := r.binary old .cons
  let ending := (s.use .round).pair (b.rank u)
  let out := b.plan.pair (log.pair ending.plan)
  apply (out.use .makeSession).cap
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks,id_eq]
  omega

end FastLDMI.HI.Code
