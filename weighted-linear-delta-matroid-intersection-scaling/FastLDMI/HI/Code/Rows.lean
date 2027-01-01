import FastLDMI.HI.Code.PlaceBound

/-! # Scalar probes and charged row searches -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "Env" => D × Directory W × ℕ
local notation "Row" => (Env) × W
local notation "Pick" => I ⊕ W

def unvisited : Cell z K
    (fun x : ((Row) × I) => x.1.1.1.unvisited x.1.2 x.2) 400 := by
  let a := Cell.left z K (Row) I
  let i := Cell.right z K (Row) I
  let b := a.fst.fst
  let u := a.snd
  let known := (b.use .seen).has i .real
  let e := (b.cell u i.asFst).use .isZero
  let f := (b.cell u i.asSnd).use .isZero
  let hit := (i.use (.inL (B := W))).use .present
  let miss : Cell z K (fun _ : (Row) × I => (none : Option (Pick))) 1 := .op .absent
  exact (known.branch miss ((e.and f).branch miss hit)).cap (of_decide_eq_true rfl)

def probe : Cell z K
    (fun x : ((Row) × ℕ) => x.1.1.1.probe x.1.2 x.1.1.2.1 x.2) 500 := by
  let a := Cell.left z K (Row) ℕ
  let i := Cell.right z K (Row) ℕ
  let lookup := a.fst.snd.fst.binary i .lookup
  let v := Cell.right z K ((Row) × ℕ) W
  let b := a.fst.fst.first W
  let u := a.snd.first W
  let lt := (i.first W).binary (b.rank u) .smaller
  let diff := ((b.owner u).eqV (b.owner v)).not
  let touch := ((b.cell u v).use .isZero).not
  let hit := (v.use (.inR (A := I))).use .present
  let miss : Cell z K (fun _ : (Row) × ℕ => (none : Option (Pick))) 1 := .op .absent
  let trial := (lt.and (diff.and touch)).branch hit (miss.first W)
  apply ((lookup.option miss trial).cap (m := 500) (of_decide_eq_true rfl)).cast
  intro x
  simp only [Board.probe]
  cases x.1.1.2.1.lookup x.2 <;> simp [ne_eq]

def scanRow : Plan z K
    (fun x : Row => x.1.1.row x.1.2.2 z.real x.1.2.1 x.2)
    (fun x => 1000*(1 + attempts x.1.1 x.1.2.1 x.1.2.2 x.2)) := by
  let a := Cell.left z K (Env) W
  let i := Cell.right z K (Env) W
  let b := a.fst
  let l := b.level i
  let d := a.snd.snd
  let odd := ((l.use .double).binary (.op .oneNat) .plus).binary d .same
  let le := l.binary d .atMost
  let unseen := (Plan.axis z K (Row) .real).seek (unvisited z K)
  let m := d.binary l .sub
  let lo := (a.snd.fst.binary m .low).plan
  let hi := (a.snd.fst.binary m .high).plan
  let normal := (Plan.interval lo hi).seek (probe z K)
  let no : Cell z K (fun _ : Row => (none : Option (Pick))) 1 := .op .absent
  apply (odd.plan.branch unseen (le.plan.branch normal no.plan)).cap
  intro x
  have h : z.real.indices.length = Fintype.card I := z.real.length_eq
  simp only [Lane.axis,h,Atom.ticks,HI.interval,List.length_range',attempts]
  split_ifs <;> omega

def slot :
    Plan z K (fun x : (Env) × ℕ => x.1.1.slot x.1.2.2 z.real x.1.2.1 x.2)
      (fun x => 2000*(1 + toll x.1.1 x.1.2.1 x.1.2.2 x.2)) := by
  let a := Cell.left z K (Env) ℕ
  let i := Cell.right z K (Env) ℕ
  let u := Cell.right z K ((Env) × ℕ) W
  let lookup := (a.snd.fst.binary i .lookup).plan
  let row := ((a.first W).pair u).plan.seq (scanRow z K)
  let assigned := ((a.fst.first W).assigned u).plan
  let no : Cell z K (fun _ : (Env) × ℕ => (none : Option (Choice T I R))) 1 := .op .absent
  let inner := no.first W
  let k := Cell.right z K (((Env) × ℕ) × W) (Pick)
  let yes := ((u.first (Pick)).pair k).use .present
  let good := row.option inner.plan yes.plan
  apply (lookup.option no.plan (assigned.branch good inner.plan)).fit
  · rintro ⟨⟨B,D',d⟩,t⟩
    simp only [Board.slot]
    cases D'.lookup t with
    | none => rfl
    | some x =>
      simp only
      split
      · cases B.row d z.real D' x <;> rfl
      rfl
  rintro ⟨⟨B,D',d⟩,t⟩
  simp only [Atom.ticks,toll]
  cases D'.lookup t with
  | none => exact of_decide_eq_true rfl
  | some x =>
    simp only
    split
    · cases B.row d z.real D' x
      · change 15 + (13 + (6 + 1000 * (1 + attempts B D' d x) + 1 + 3 + 3)) ≤ 2000 * (1 + attempts B D' d x)
        omega
      · change 15 + (13 + (6 + 1000 * (1 + attempts B D' d x) + 1 + 3 + 8)) ≤ 2000 * (1 + attempts B D' d x)
        omega
    exact of_decide_eq_true rfl

end FastLDMI.HI.Code
