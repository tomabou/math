import FastLDMI.TS2.Transfer.Single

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

def board (a : Surface P All x L) (d : Genuine.Open P All x L X) : Shelf a.ports K :=
  d.family (heads := a.ports) a (Span.all V) (fun _ => rfl)

def slots (x : Bed V K) (X : Info V K) : Slots V := ⟨x.m,univ,X.height⟩

theorem table (a : Surface P All x L) (d : Genuine.Open P All x L X) :
    Direct.Open (board a d) (Outputs P x L id) :=
  fun j => ⟨d.sound (heads := a.ports) a (Span.all V) (fun _ => rfl) j,rfl⟩

theorem board_slots (a : Surface P All x L) (d : Genuine.Open P All x L X) :
    (board a d).slots = slots x X := by
  have v := d.frame (heads := a.ports) a (Span.all V) (fun _ => rfl)
  exact congrArg (fun z => Slots.mk x.m z X.height) v.usable

theorem board_rows (a : Surface P All x L) (d : Genuine.Open P All x L X) :
    (board a d).rows = X.grade :=
  d.rows (heads := a.ports) a (Span.all V) (fun _ => rfl)

theorem board_mask (a : Surface P All x L) (d : Genuine.Open P All x L X)
    (u : (board a d).slots.Allowed D) : (board a d).mask D = D.biUnion X.output := by
  ext j
  exact (d.mask (heads := a.ports) a (Span.all V) (fun _ => rfl) u j).trans mem_biUnion.symm

theorem exact_at (a : Surface P All x L) (p : Alt P.mat) (u : Singles P t)
    {s : Shelf a.ports K} (v : Direct.Open s (cover P x L t))
    (ok : (accepts a.ports (gate x t)) (s.flags.virtual (s.read D))) :
    settled P x.q t (s.mask D) := by
  apply (gate_iff a u p _).mp
  obtain ⟨z,w,k⟩ := Direct.realize _ _ _ (fun j => (v j).1) (guard a p t) ok
  refine ⟨z,w,fun i => ?_⟩
  change proposal _ _ _ (Arms.parts _ (s.mask D) i) _
  rw [s.mask_at]
  exact k i

theorem virtual_at (a : Surface P All x L) (p : Alt P.mat) (u : Singles P t)
    {s : Shelf a.ports K} (v : Direct.Open s (cover P x L t))
    (z : settled P x.q t D) :
    ∃ j, accepts a.ports (gate x t) (s.flags.virtual j) := by
  obtain ⟨_,m,_⟩ := (gate_iff a u p _).mpr z
  exact Direct.lift v (guard a p t) m


end
end FastLDMI.TS2.Transfer
