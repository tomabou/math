import FastLDMI.TS2.Transfer.Exact

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}

theorem terminal_transfer {S T : Table V K} {o : V → ℤ} {E : Rep V K}
    (a : S.SameLaw (Table.terminal K q)) (b : T.SameLaw (Table.terminal K o))
    (m : S.legal D) (e : S.Exact D E) : T.legal D ∧ T.Exact D E := by
  have y : D = ∅ := (a.legal _).mp m
  subst D
  have j := (b.legal ∅).mpr rfl
  refine ⟨j,(b.exact j).mpr ?_⟩
  have r := Layer.unique (Table.terminal_exact K q) ((a.exact m).mp e)
  exact (Table.terminal_exact K o).change r

theorem move {S T : Table V K} {o : V → ℤ} {u : Record V K}
    (a : S.SameLaw (Table.terminal K q)) (b : T.SameLaw (Table.terminal K o))
    (m : Genuine.Valid h S u) : Genuine.Valid h T u := by
  refine ⟨m.toBoard,?_⟩
  intro i hi
  obtain ⟨p,⟨s,j,e⟩,k⟩ := m.actual i hi
  exact ⟨p,⟨s,terminal_transfer a b j e⟩,k⟩

theorem previous (a : Surface P All x L) (p : Alt P.mat) (u : Singles P t)
    (j : Names x.m) (k : Part (name x.m) j) (e : k.val ∈ t) :
    (Outputs P x L id j).SameLaw (Table.terminal K (x.q ∘ Subtype.val)) := by
  have d := a.single_at k.val (u _ e)
  have y : x.m k.val = j.val := congrArg Subtype.val k.property
  rw [y] at d
  exact d.law (a.child (Span.all V) j) p _


end
end FastLDMI.TS2.Transfer
