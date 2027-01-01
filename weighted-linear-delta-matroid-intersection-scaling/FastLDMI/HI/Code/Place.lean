import FastLDMI.HI.Code.Sort

/-! # The four stable passes of a forest mutation -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

abbrev Placement (U : Type) :=
  (U → ℕ) × (U → ℕ) × ℕ × Finset U × Finset U × Finset U × U × U × (U → U)

local notation "W" => V T I R
local notation "N" => size T I R
local notation "P" => Placement W

def tie (x : P) := tieKey x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
def row (x : P) := rowKey x.1 x.2.2.2.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
def fresh (x : P) := freshKey x.2.2.2.2.1
def band (x : P) := bandKey x.2.2.1 x.2.2.2.1 x.2.1

def tieCell : Cell z K (fun p : P × W => tie p.1 p.2) 200 := by
  let v := Cell.right z K P W
  let a := (Cell.left z K P W).snd.snd.snd.snd.snd
  let b := a.fst.hasV v
  let c := v.eqV a.snd.snd.fst
  let one : Cell z K (fun _ : P × W => (1:ℕ)) 1 := .op .oneNat
  exact (b.branch (one.use .double) (c.branch (.op .zNat) one)).cap (of_decide_eq_true rfl)

def rowCell : Cell z K (fun p : P × W => row p.1 p.2) 200 := by
  let v := Cell.right z K P W
  let x := Cell.left z K P W
  let a := x.snd.snd.snd.snd
  let b := a.fst.hasV v
  let c := a.snd.fst.hasV v
  let prev := a.snd.snd.snd.snd.get v .vertex
  let n : Cell z K (fun _ : P × W => Fintype.card W) 1 :=
    (Cell.op (.len .vertex)).cast (fun _ => axis_len z)
  let q := n.binary (x.fst.get prev .number) .sub
  let w := c.branch a.snd.snd.fst v
  exact (b.branch q (x.fst.get w .number)).cap (of_decide_eq_true rfl)

def freshCell : Cell z K (fun p : P × W => fresh p.1 p.2) 200 := by
  let v := Cell.right z K P W
  let a := (Cell.left z K P W).snd.snd.snd.snd
  exact ((a.fst.hasV v).branch (.op .oneNat) (.op .zNat)).cap (of_decide_eq_true rfl)

def bandCell : Cell z K (fun p : P × W => band p.1 p.2) 200 := by
  let v := Cell.right z K P W
  let a := (Cell.left z K P W).snd
  let late := a.snd.fst.binary (.op .oneNat) .plus
  let level := a.fst.get v .number
  exact ((a.snd.snd.fst.hasV v).branch level late).cap (of_decide_eq_true rfl)

def placeTime (x : P) :=
  let a := pass x.1 (tie x)
  let b := pass a (row x)
  let c := pass b (fresh x)
  1000*N + sortTime z x.1 (tie x) + sortTime z a (row x) +
    sortTime z b (fresh x) + sortTime z c (band x)

def orderKeys : Plan z K
    (fun x : P => pass (pass (pass (pass x.1 (tie x)) (row x)) (fresh x)) (band x))
    (placeTime z) := by
  let r := ((Cell.input z K P).fst).plan
  let a := (r.pair (Plan.tab .vertex (tieCell z K))).seq (sort z K)
  let b := (a.pair (Plan.tab .vertex (rowCell z K))).seq (sort z K)
  let c := (b.pair (Plan.tab .vertex (freshCell z K))).seq (sort z K)
  let d := (c.pair (Plan.tab .vertex (bandCell z K))).seq (sort z K)
  apply d.cap
  intro x
  change ((1+1+1 + (4+z.axis.len*204) + 2 + sortTime z x.1 (tie x) + 1 +
    (4+z.axis.len*204) + 2 + sortTime z (pass x.1 (tie x)) (row x) + 1 +
    (4+z.axis.len*204) + 2 + sortTime z (pass (pass x.1 (tie x)) (row x)) (fresh x) + 1 +
    (4+z.axis.len*204) + 2 + sortTime z (pass (pass (pass x.1 (tie x)) (row x))
      (fresh x)) (band x) + 1)) ≤ placeTime z x
  have h : z.axis.len < N := by rw [axis_len]; exact size.support
  unfold placeTime
  dsimp only
  omega

end FastLDMI.HI.Code
