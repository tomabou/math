import FastLDMI.HI.Code.Directory

/-!
# Programs for checking a permutation and traversing its order
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R A : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "Rank" => W → ℕ
local notation "Inv" => ℕ → Option W

def Plan.lookup {z : Schedule T I R} {K : Type} [Field K] [DecidableEq K]
    {i : A → ℕ} {r : A → Inv} {t u : A → ℕ}
    (a : Plan z K r t) (b : Plan z K i u) :
    Plan z K (fun x => r x (i x)) (fun x => t x + u x + 3) :=
  ⟨_,.lookup a.run b.run,fun x => Nat.add_le_add_right (Nat.add_le_add (a.le x) (b.le x)) _⟩

def checkOne :
    Plan z K (fun p : ((Rank) × (Inv)) × W =>
      p.1.1 p.2 < z.axis.len ∧ p.1.2 (p.1.1 p.2) = some p.2) (fun _ => 100) := by
  let x := Cell.left z K ((Rank) × (Inv)) W
  let i := Cell.right z K ((Rank) × (Inv)) W
  let r := x.fst.get i .number
  let lo := r.binary (.op (.len .vertex)) .smaller
  let probe := x.snd.plan.lookup r.plan
  let y := Cell.right z K (((Rank) × (Inv)) × W) W
  let eq := y.eqV (i.first W)
  let hit := probe.option (Cell.op .falsity).plan eq.plan
  apply (lo.plan.binary hit .both).fit
  · rintro ⟨⟨a,b⟩,j⟩
    dsimp only
    cases b (a j) <;> simp [Lane.axis]
  intro p
  simp only [Atom.ticks]
  split <;> exact of_decide_eq_true rfl

def check :
    Plan z K (fun r : Rank => Bins.check z.axis r = true)
      (fun r => 300*(N + peak z r)) := by
  let checks := (Plan.axis z K ((Rank) × (Inv)) .vertex).all (checkOne z K)
  apply ((invert z K).letIn checks).fit
  · intro r
    simp [Bins.check,Lane.axis]
  intro r
  simp only [Lane.axis,axis_count,size]
  omega

def order :
    Plan z K (Bins.order z.axis) (fun r => 300*(N + peak z r)) := by
  let start := (Cell.op (A := Inv) (z := z) (K := K) .zNat).plan
  let stop := (Cell.op (A := Inv) (z := z) (K := K) (.len .vertex)).plan
  let a := (Cell.left z K (Inv) ℕ).plan
  let b := (Cell.right z K (Inv) ℕ).plan
  let p := (Plan.interval start stop).collect (a.lookup b)
  apply ((invert z K).seq p).fit
  · intro r
    simp [Bins.order,HI.interval,Lane.axis,List.range_eq_range']
  intro r
  simp only [Atom.ticks,Lane.axis,HI.interval,List.length_range',axis_len,size]
  omega

def histogram :
    Plan z K (fun r : Rank => Bins.histogram r z.axis.indices)
      (fun r => 100*(N + peak z r)) := by
  let i := Cell.right z K (Rank) W
  let k := (Cell.left z K (Rank) W).get i .number
  let out := Cell.right z K ((Rank) × W) ℕ
  let bump := out.binary (.op .oneNat) .plus
  let base : Cell z K (fun _ : Rank => (0:ℕ)) 1 := .op .zNat
  apply ((Plan.axis z K (Rank) .vertex).scatter base k bump).cap
  intro r
  simp only [Lane.axis,axis_count,size,peak,Atom.ticks]
  omega

def maximum :
    Plan z K (fun k : Rank => peak z k) (fun _ => 100*N) := by
  let i := (Cell.right z K (Rank) W).first ℕ
  let k := ((Cell.left z K (Rank) W).first ℕ).get i .number
  let out := Cell.right z K ((Rank) × W) ℕ
  let cmp := (k.binary out .atMost).branch out k
  let base : Cell z K (fun _ : Rank => (0 : ℕ)) 1 := .op .zNat
  apply ((Plan.axis z K (Rank) .vertex).fold base cmp).cap
  intro r
  simp only [Lane.axis,axis_count,size,Atom.ticks]
  omega

end FastLDMI.HI.Code
