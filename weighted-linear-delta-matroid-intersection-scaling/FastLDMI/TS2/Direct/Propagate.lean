import FastLDMI.TS2.Direct.Board

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

open Table

theorem propagate (t : Join g R h B k f l)
    (y : Firm k ((node g R B k f).rise k l))
    (m : Open s R) (off : ∀ i j, g i = g j → B i j = 0)
    (q : Solution u k s.slots (gram s.rows (tight (join g R).q B))
      (s.rows *ᵥ exactRow (join g R).q k f)) :
    Genuine.Valid k ((node g R B k f).rise k l) (s.combine k u) := by
  have z := prepare t y m off
  let w := board z q
  let c := t.decompose (allP g)
  refine ⟨w,?_⟩
  intro i h
  let j : ↥(s.combine k u).indices := ⟨i,h⟩
  have e (r : V → K) :
      (∃ x, proposal k ((node g R B k f).rise k l) (· ⊆ univ) (w.flag.support j) x ∧ x.reads r) ↔
        (w.flag.arm j).reads r := by
    rw [←all_at g,c.rule,Shelf.source_support w,←pass_iff m (c.context r)]
    exact answer z q w j r
  obtain ⟨r,b,_⟩ := w.separates j
  obtain ⟨x,v,_⟩ := (e r).mpr b
  refine ⟨x,v,fun r => ⟨fun p => (e r).mp ⟨_,v,p⟩,?_⟩⟩
  intro p
  obtain ⟨a,b,n⟩ := (e r).mpr p
  exact (proposal_same b v).mp n

end Direct

end
end FastLDMI.TS2
