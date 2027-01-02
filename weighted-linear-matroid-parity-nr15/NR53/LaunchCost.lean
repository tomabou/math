import NR53.SelectMotion
import NR53.StartCost
import NR53.PricedMove
import NR53.Issued
import NR53.SimplifyCost

/-! Real data at the first decision point in an arbitrary digit.
The original bit weights and the private-pair list occur only in
the correctness proof of the preparation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

section

abbrev Task (F : Type) := Input F × TreeData
abbrev PreparedData (F : Type) := Answer × Key F × TreeData

def data (x : Task F) : Legs.Data F := (x.1,x.2.2.1)
def prepare (x : Task F) : PreparedData F :=
  let u := Legs.opening (data x)
  (u.1,u.2,Forest.simplify x.1.rows u.1.2 x.2)

def ask (x : Input F) (b : PreparedData F) :=
  Forest.request x.rows x.pairs x.2.2 b.2.2 b.1.2

def moveJob (x : Input F) (b : PreparedData F) : Forest.CommonJob F :=
  (ask x b,b.2.1)

def issue (x : Input F) (b : PreparedData F) :=
  Forest.forward (moveJob x b)

def run (x : Task F) := (prepare x, issue x.1 (prepare x))

def start (x : Task F) : Snapshot x.1.rows x.1.pairs x.2.1 :=
  ⟨∅,univ,∅,readTree x.1.rows x.2,x.2.1+1⟩

def current (x : Task F) (b : PreparedData F) :
    Snapshot x.1.rows x.1.pairs b.2.2.1 :=
  ⟨x.1.decode b.1.1,singles (x.1,b.1),∅,readTree x.1.rows b.2.2,
    Forest.count b.2.2+1⟩

variable {x : Task F} {c : Fin x.1.pairs → ℤ}

structure Starts (x : Task F) (c : Fin x.1.pairs → ℤ) : Prop where
  pos : 0 < x.1.rows
  work : x.1.weight = markedCost c ∅
  weak : Weak x.1.matrix x.1.weight (start x).dual
  setup : Prepared x.1.matrix c (start x)
  full : ∃ K, Completed x.1.matrix K ∅

namespace Starts
variable (h : Starts x c)
include h

theorem basis : Valid (Legs.solved (data x)) :=
  (Legs.start_spec _ _ h.pos (fun _ => rfl) h.weak).1

theorem first :
    let u := current x (prepare x)
    Ready x.1.matrix c u ∧ (∃ k, Prefix x.1.matrix c (start x) u k) ∧
      Presents x.1.matrix u.chosen u.live x.1.weight u.dual (prepare x).2.1 := by
  obtain ⟨_,t,q⟩ := Legs.start_spec (data x) (start x).dual h.pos (fun _ => rfl) h.weak
  let u := current x (prepare x)
  have m : MaxTie x.1.matrix (markedCost c (start x).marks)
      (start x).dual (start x).chosen (start x).live u.chosen u.live := by
    rw [show (start x).marks = ∅ from rfl,← h.work]
    exact t
  obtain ⟨ρ,e,d,v⟩ := Forest.simplify_spec x.2
    (show ∀ i : Fin x.1.rows, (prepare x).1.2 i.val = true ↔ i ∈ u.live from
      fun i => by simp [u,current,singles])
  have a := h.setup.clear_with (.start h.setup.valid) m d v
  have f : u = settled (start x) u.chosen u.live ((start x).dual.fold ρ) := by
    have e' : u.dual = (start x).dual.fold ρ := e
    have num : u.vertices = u.dual.live.card+1 :=
      congrArg (·+1) (Forest.live_count _ _).symm
    have h₁ := congrArg (fun v => Snapshot.mk u.chosen u.live u.marks u.dual v) num
    have h₂ := congrArg (fun t => settled (start x) u.chosen u.live t) e'
    exact h₁.trans h₂
  refine ⟨?_,?_,?_⟩
  · change Ready _ _ u; exact f.symm ▸ a.1
  · change ∃ k, Prefix _ _ _ u k
    obtain ⟨k,p⟩ := a.2
    exact ⟨k,by rw [f]; exact p⟩
  · obtain ⟨B,n,D,R,e,l,g,b,w,r⟩ := q
    exact ⟨B,n,D,R,e,l,g,b,⟨w.toPhysical,w.layout,w.nonneg,w.zero,w.price⟩,r⟩

end Starts

end

/-! The computed first event is admissible. Its continuation with
any verified maximum tie and the charged simplifier strictly lowers
the same measure as the numerical proof. -/
section
variable {x : Task F} {c : Fin x.1.pairs → ℤ}

def right (x : Task F) := readTree x.1.rows (run x).2

structure Segment (x : Task F) (c : Fin x.1.pairs → ℤ)
    (u : Snapshot x.1.rows x.1.pairs x.2.1) (t : Prices x.1.rows x.2.1) : Prop where
  ready : Ready x.1.matrix c u
  prefix_ok : ∃ k, Prefix x.1.matrix c (start x) u k
  finish : u.live = ∅ → Completed x.1.matrix u.chosen ∅ ∧
    ∀ K, Completed x.1.matrix K ∅ → cost x.1.weight u.chosen ≤ cost x.1.weight K
  legal : 0 < u.live.card → Feasible x.1.matrix x.1.weight t u.chosen u.live
  next : 0 < u.live.card →
    ∀ J T, MaxTie x.1.matrix x.1.weight t u.chosen u.live J T →
    ∀ ρ, t.Respects T ρ → (t.fold ρ).Simple T →
      let z := settled u J T (t.fold ρ)
      Ready x.1.matrix c z ∧ (∃ d, Prefix x.1.matrix c (start x) z d) ∧ z.todo < u.todo

theorem Starts.verified (h : Starts x c) :
    Forest.admissible (moveJob x.1 (prepare x)) ∧
    Segment x c (current x (run x).1) (right x) := by
  let b := prepare x
  let u := current x b
  obtain ⟨r,⟨k,p⟩,q⟩ := h.first
  have w : x.1.weight = markedCost c u.marks := h.work
  have v : Feasible x.1.matrix x.1.weight u.dual u.chosen u.live := by
    rw [w]; exact r.valid
  have done (l : u.live = ∅) := (show Feasible x.1.matrix x.1.weight u.dual u.chosen ∅
    from by rwa [← l]).final_minimum
  have step (pos : 0 < u.live.card) :
      Forest.admissible (moveJob x.1 b) ∧
      Feasible x.1.matrix x.1.weight (right x) u.chosen u.live ∧
        ∀ J T, MaxTie x.1.matrix x.1.weight (right x) u.chosen u.live J T →
        ∀ ρ, (right x).Respects T ρ → ((right x).fold ρ).Simple T →
          let z := settled u J T ((right x).fold ρ)
          Ready x.1.matrix c z ∧ (∃ d, Prefix x.1.matrix c (start x) z d) ∧
            z.todo < u.todo := by
    obtain ⟨K,f⟩ := h.full
    have y : u.live.card%2 = 0 := by
      have e := v.basis.2
      have t := f.2
      rw [card_empty] at t
      omega
    obtain ⟨G,l⟩ := Forest.layout x.1.rows b.2.2 u.live r.nested v.odd r.simple y pos
    have z : ∃ f, G.Maxima x.1.matrix x.1.weight u.dual u.chosen u.live f := by
      rw [w]
      exact Locations.all_endpoints l.fits r.coherent r.valid r.exhausted f l.reduced
    have m : ∀ i : Fin x.1.rows, b.1.2 i.val = true ↔ i ∈ u.live :=
      fun i => by simp [u,current,singles]
    have a : Forest.admissible (moveJob x.1 b) ∧
        Forest.Instruction G x.1.matrix x.1.weight u.dual u.chosen u.live (right x) :=
      l.works (a := x.1.2.2) (key := b.2.1) m q v z f pos
    refine ⟨a.1,?_⟩
    have e := a.2
    rw [w] at e ⊢
    exact r.advance p l.fits l.paths l.reduced rfl e
  refine ⟨?_,r,⟨k,p⟩,done,fun pos => (step pos).2.1,fun pos => (step pos).2.2⟩
  intro a f
  have j : 0 < u.live.card := (Forest.ForSet.awake_iff (a:=x.1.2.2) (t:=b.2.2)
    (p:=x.1.pairs) (S:=u.live) (w:=b.1.2) (fun i => by simp [u,current,singles])).mp a
  exact (step j).1 a f

theorem Starts.segment (h : Starts x c) :
    Segment x c (current x (run x).1) (right x) := h.verified.2

end

end NR53.Launch
