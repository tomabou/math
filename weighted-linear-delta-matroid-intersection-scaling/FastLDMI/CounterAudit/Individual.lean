import FastLDMI.CounterAudit.Common
import FastLDMI.Window.Ship.All

/-! The same counters on the local-axis path for an individual trial. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding
variable [DecidableEq T] [DecidableEq W] [Field K] [DecidableEq K] [Fintype U] [DecidableEq U]

def ship (v : Axis U) (β : MM.Bank) (b : Numeric.Tree T W) (w : W)
    (e : U → Axes T I) (g : Axes T I → U) (x : Arbor.Store (Axes T I) K)
    (t : Finset T) (u : ℤ) : Result (Epoch.Output U K) :=
  let y := Cells.install v (Recode.view e g x)
  let s := Ship.tickets v e b w t
  let p := Cells.vector v (g ∘ mate ∘ e)
  let r := Cells.vector v (fun _ => (none : Option U))
  let a := Stations.elements v
  let h := Ship.warm v p.value s.value y.value u
  let z := travel v β p.value r.value a.val s.value 0 u h.value
  ⟨z.value,y.cost+s.cost+p.cost+r.cost+a.time+h.cost+z.cost+96⟩

theorem ship_ok (v : Axis U) (β : MM.Bank) (b : Numeric.Tree T W) (w : W)
    (e : U → Axes T I) (g : Axes T I → U) (x : Arbor.Store (Axes T I) K)
    (t : Finset T) (u : ℤ) :
    ship v β b w e g x t u = Ship.launch v β b w e g x t u := by
  simp only [ship,travel_ok]
  rfl

variable [DecidableEq I]

def ask (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (b : Numeric.Tree T W)
    (D : Distance.MatrixD (Axes T I) W) (x : Arbor.Store (Axes T I) K) (t : Finset T)
    (w : W) (r : ℕ) : Result (Option (Ship.Packet (Axes T I) K)) :=
  let c := Boxes.sector a v b D w
  let y := Boxes.form v c.val
  match y.value with
  | none => ⟨none,c.time+y.cost+4⟩
  | some k =>
    let d := twice r
    let z := ship k.ax β b w k.out k.into x t d.value
    ⟨some ⟨c.val,k,z.value⟩,c.time+y.cost+z.cost+(60+d.events.length)⟩

theorem ask_ok (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (b : Numeric.Tree T W)
    (D : Distance.MatrixD (Axes T I) W) (x : Arbor.Store (Axes T I) K) (t : Finset T)
    (w : W) (r : ℕ) : ask a v β b D x t w r = Ship.ask a v β b D x t w r := by
  simp only [ask,Ship.ask,ship_ok,(twice_ok _).1,(twice_ok _).2]
  cases (Boxes.form v (Boxes.sector a v b D w).val).value <;> rfl

def answer (p : Option (Ship.Packet V K)) : Evaluation ℕ :=
  let u := match p with
    | none => 0
    | some y => y.answer.1
  let z := half u
  ⟨z.value,[.tag,.branch,.load,.load] ++ z.events⟩

omit [Field K] [DecidableEq K] in
theorem answer_ok (p : Option (Ship.Packet V K)) :
    (answer p).Emits (match p with
      | none => 0
      | some y => (y.answer.1 / 2).toNat) 11 := by
  cases p with
  | none => exact ⟨rfl,rfl⟩
  | some y => exact ⟨(half_ok _).1,rfl⟩

def sample (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (b : Numeric.Tree T W)
    (D : Distance.MatrixD (Axes T I) W) (x : Arbor.Store (Axes T I) K) (t : Finset T)
    (q : W → Option ℕ) (w : W) : Result ℕ :=
  let z := ask a v β b D x t w ((q w).getD 0)
  let r := answer z.value
  ⟨r.value,z.cost+(53+r.events.length)⟩

theorem sample_ok (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (b : Numeric.Tree T W)
    (D : Distance.MatrixD (Axes T I) W) (x : Arbor.Store (Axes T I) K) (t : Finset T)
    (q : W → Option ℕ) (w : W) : sample a v β b D x t q w = Ship.sample a v β b D x t q w := by
  simp only [sample,Ship.sample,ask_ok,(answer_ok _).1,(answer_ok _).2]
  cases (Ship.ask a v β b D x t w ((q w).getD 0)).value <;> rfl

theorem estimate_ok (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) (b : Numeric.Tree T W)
    (D : Distance.MatrixD (Axes T I) W) (x : Arbor.Store (Axes T I) K) (t : Finset T)
    (F : Finset W) (q : W → Option ℕ) :
    Cells.tab a (Cells.ifHere F (sample a v β b D x t q) 0) = Ship.estimate a v β b D x t F q := by
  rw [funext (sample_ok a v β b D x t q)]
  rfl

end
end FastLDMI.CounterAudit
