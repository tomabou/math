import FastLDMI.TS2.Direct.Support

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

theorem prepare (u : Join g R h B k f l)
    (v : Firm k ((node g R B k f).rise k l)) (m : Open s R)
    (off : ∀ i j, g i = g j → B i j = 0) :
    s.Preparatory k (tight (join g R).q B) (exactRow (join g R).q k f) := by
  have b := tight_alt u.alt (join g R).q
  refine ⟨u.ready.exact.unit,b,s.valid_slots,gram_alt _ b,s.no_inside ?_,?_⟩
  · intro i j t
    simp [tight_apply,off _ _ t]
  intro d w e
  obtain ⟨p,rfl⟩ := Shelf.has w
  exact neutral u v m ((s.close _ _).mpr e)

theorem total (t : Join g R h B k f l)
    (y : Firm k ((node g R B k f).rise k l))
    (m : Open s R) (off : ∀ i j, g i = g j → B i j = 0) :
    s.slots.Total (gram s.rows (tight (join g R).q B)) (s.rows *ᵥ exactRow (join g R).q k f) := by
  refine Shelf.total_at (prepare t y m off) ?_ ?_
  · apply eq_univ_of_forall
    intro i
    apply (s.usable ⟨i,rfl⟩).mpr
    rw [(m _).2]
    exact mem_univ _
  intro r n
  obtain ⟨d,u,e,q⟩ := y.pick (W:=allOf (allP g)) (fun _ _ => subset_univ _) n
  obtain ⟨x,v,_⟩ := ((t.decompose (allP g)).rule d r).mp ⟨u,e,q⟩
  exact lift m ((t.decompose (allP g)).context r) v

end Direct

end
end FastLDMI.TS2
