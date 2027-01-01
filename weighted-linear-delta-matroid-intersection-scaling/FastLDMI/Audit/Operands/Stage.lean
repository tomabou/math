import FastLDMI.Global.Press.Compile
import FastLDMI.Global.Delivery.One
import FastLDMI.Global.Strip.Strand
import FastLDMI.Execution.Steps.Events

/-! # The apparent function call under ref in Delivery.bucket

The two Bool-addressed arrays are tabulated by ranking and retained
as a pair of handles. The other producer is the empty sentinel.
Reading the selected handle is one addressed fetch, independent of
the number of entries of either array. -/

open LDMI
namespace FastLDMI.Audit.Operands.Orders
open Global Global.Finder Global.Delivery Steps
noncomputable section
variable {V U W K : Type}

set_option maxHeartbeats 90000

abbrev Pair (V : Type) := (V → ℤ) × (V → ℤ)

def fetch (p : Pair V) (b : Bool) : Evaluation (V → ℤ) :=
  ⟨if b then p.2 else p.1,[.fetch]⟩

def Represents (p : Pair V) (t : Stage V K) :=
  ∀ b, (fetch p b).Emits (t.order b) (Pulse.ref (t.order b)).time

theorem sentinel (V K : Type) [Field K] :
    Represents ((fun _ => 0),(fun _ => 0)) (Global.Strip.zeroStage V K) := by
  intro b
  cases b <;> exact ⟨rfl,rfl⟩

def both (e : Axis U) (D : Press.Layout V U) (s : Slots V) (q : V → ℤ) := do
  let f ← Press.grades e D q
  let h ← Press.priorities e D s
  Pulse.join f h

theorem pair_paid (e : Axis U) (D : Press.Layout V U) (s : Slots V) (q : V → ℤ) :
    let t := both e D s q
    let r := Press.ranking e D s q
    r.val = (fun b => (fetch t.val b).value) ∧
    t.time = (Press.grades e D q).time + (Press.priorities e D s).time + 6 ∧
    r.time = t.time + 2 := by
  refine ⟨rfl,?_⟩
  simp only [Press.ranking,both,Pulse.bind_time,Pulse.join,Pulse.ref_time]
  omega

variable [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem compiled (e : Axis U) (D : Press.Layout V U) (k : V) (s : Slots V)
    (q : V → ℤ) (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) (δ : Bool) :
    Represents (both e D s q).val (Press.compile e D k s q a l m η δ).val :=
  by
    rw [Press.compile_val]
    intro b
    have v := congrFun (Press.ranking_val e D s q) b
    exact ⟨v,rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem charge {A B : Type} (q : Bool → V → ℤ) (g : Tag)
    (u : Pulse A) (run : ℕ → (V → ℤ) → A → Pulse B) (p : Pair V)
    (v : (fetch p g.2).Emits (q g.2) (Pulse.ref (q g.2)).time) :
    let t := fetch p g.2
    let r := run g.1 t.value u.val
    let y := do
      let L ← Pulse.fst g
      let b ← Pulse.snd g
      let z ← Pulse.ref (q b)
      let x ← u
      run L z x
    y.val = r.val ∧ y.time =
      (2+1) + (2+1) + (t.events.length+1) + (u.time+1) + r.time := by
  obtain ⟨f,c⟩ := v
  simp only [Pulse.bind_val,Pulse.bind_time,Pulse.fst,Pulse.snd,
    f,c,Pulse.ref_time,Pulse.ref_val,true_and]
  omega

omit [Fintype V] [Fintype W] in
theorem use_bucket (T : MM.Seed) (v : Axis V) (w : Axis W) (M m n : ℕ)
    (C : Finset V) (t : Stage V K) (P : List (Shot V W K)) (g : Tag)
    (Z : Matrix V W K) (p : Pair V) (h : Represents p t) :
    let q := fetch p g.2
    let u := prepare v C g P
    let r := Inventory.scatter T v w C M g.1 n m q.value u.val Z
    let y := bucket T v w M m n C t P g Z
    y.val = r.val ∧ y.time =
      (2+1) + (2+1) + (q.events.length+1) + (u.time+1) + r.time :=
  charge t.order g (prepare v C g P)
    (fun L z u => Inventory.scatter T v w C M L n m z u Z) p (h g.2)

end
end FastLDMI.Audit.Operands.Orders
