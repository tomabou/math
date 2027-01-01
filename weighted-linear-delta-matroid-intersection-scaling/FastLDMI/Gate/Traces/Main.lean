import FastLDMI.Gate.Traces.Form

/-! # A unique, cost-preserving log for every finite view execution -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

variable {mate : V → V} {X : Store V K} {M : Matrix V V K}
    {z : V → Spoke.Cell V K} {g : ℕ}
    {v w : Platter.View V K} {l r : Log V K} {t : ℕ}

theorem Runs.det (a : Runs d mate X M z g v l) (b : Runs d mate X M z g w r) :
    v = w ∧ l = r :=
  (form d mate X M z g).det a b

theorem Runs.exec (a : Runs d mate X M z g v l) :
    (Gate.View.form d mate X M z g).run v (bill d l) := by
  rw [← form_flow]
  exact ((form d mate X M z g).sound a).1

theorem Runs.valid (a : Runs d mate X M z g v l) :
    ∀ c ∈ issued l, c.good d :=
  ((form d mate X M z g).sound a).2

/-- From a trace one recovers the same answer and exact clock even
without a scene hypothesis. -/
theorem Runs.exact (a : Runs d mate X M z g v l) :
    let p := Platter.Concrete.form d mate X M z g
    p.val = v ∧ p.time = overhead d l + ((issued l).map Child.charge).sum := by
  have q := (Gate.View.form d mate X M z g).agrees a.exec
  rw [Gate.View.form_old,split] at q
  exact q

theorem run_iff (v : Platter.View V K) (t : ℕ) :
    (Gate.View.form d mate X M z g).run v t ↔
      ∃! l, Runs d mate X M z g v l ∧ bill d l = t := by
  rw [← form_flow]
  exact (form d mate X M z g).bidirectional v t

/-- An operational observation. In particular the child log is an
ordered list with multiplicity, not a set of possible inputs. -/
theorem trace (s : Gate.View.Safe d mate X M z g) :
    let p := Platter.Concrete.form d mate X M z g
    ∃! l, Runs d mate X M z g p.val l ∧ (∀ x ∈ issued l, x.good d) ∧
      p.time = overhead d l + ((issued l).map Child.charge).sum := by
  obtain ⟨l,⟨r,e⟩,_⟩ := (run_iff _ _).mp (Gate.View.form_run s)
  exact ⟨l,⟨r,r.valid,e.symm.trans (split d l)⟩,fun p h => (h.1.det r).2⟩

theorem call_list (s : Gate.View.Safe d mate X M z g) :
    let p := Platter.Concrete.form d mate X M z g
    ∃! cs : List (Child V K),
      (∀ x ∈ cs, d.desk.process x.b x.arg x.answer x.time) ∧
      ∃ l, Runs d mate X M z g p.val l ∧ issued l = cs ∧
        p.time = overhead d l + (31*cs.length + (cs.map Child.time).sum) := by
  obtain ⟨l,⟨r,a,e⟩,_⟩ := trace s
  refine ⟨issued l,⟨a,l,r,rfl,e.trans (congrArg (overhead d l + ·) (fixed_total _))⟩,?_⟩
  rintro cs ⟨_,p,b,rfl,_⟩
  exact congrArg issued (b.det r).2

end
end FastLDMI.Gate.Traces
