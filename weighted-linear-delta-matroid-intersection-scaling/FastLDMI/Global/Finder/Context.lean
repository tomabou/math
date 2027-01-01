import FastLDMI.Global.Finder.Substitution
import FastLDMI.Forest.Formation

/-! # One-probe semantics and the context for a branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


def proposal (k : V) (S : Table V K) (W : Finset V → Prop)
    (d : Finset V) (p : Arms.Point k K) : Prop :=
  W d ∧ S.legal d ∧ S.Exact d p.plane

def probe (k : V) (S : Table V K) (W : Finset V → Prop) (d : Finset V) (r : V → K) :=
  ∃ p, proposal k S W d p ∧ p.reads r

theorem proposal_same {p q : Arms.Point k K} (x : proposal k S W D p) (y : proposal k S W D q) :
    p.reads r ↔ q.reads r := p.read_equiv q (Layer.unique x.2.2 y.2.2) _

theorem probe_iff (s : S.Good k) :
    probe k S W D r ↔ W D ∧ S.legal D ∧ ∃ P, S.Exact D P ∧ Tests P k r := by
  constructor
  · rintro ⟨p,⟨y,j,e⟩,a⟩; exact ⟨y,j,_,e,(p.eq_read _).mpr a⟩
  rintro ⟨y,j,P,e,t⟩
  obtain ⟨v,p⟩ := s.full.lines P ⟨D,j,e⟩
  exact ⟨⟨P,v,e.plane,p⟩,⟨y,j,e⟩,p.tests.mp t⟩

def armsTest (h : Heads g) (k : V) (C : Change V K) (r : V → K)
    (p : ∀ i, Ports h K i) := Tests (C * product p) k r

theorem product_plane (p : ∀ i, Ports h K i) : Plane (product p) :=
  Bundle.plane (fun i => (p i).valid)

theorem product_even (p : ∀ i, Ports h K i) : Polar.Even (product p) :=
  Bundle.even (fun i => ray_even (p i).valid (p i).ray)

theorem test_context (e : Preserves (fun _ => 1) (fun _ => 1) C) :
    Context (tests h K) (armsTest h k C r) := by
  intro p ok i
  have t (p : ∀ i, Ports h K i) := e.toIso.map (product_plane p)
  have u (p : ∀ i, Ports h K i) := e.even (product_plane p) (product_even p)
  have n : r ≠ 0 := by
    obtain ⟨z,v,x,m⟩ := over (t p) (u p) k
    exact fun eq => m (ok _ v x (by rw [eq,zero_dotProduct]))
  obtain ⟨R,y⟩ := opposite_exists k r n
  let E := C⁻¹ * R
  have planeE : Plane E := e.toIso.inv.map y.plane
  have iff (p : ∀ i, Ports h K i) : armsTest h k C r p ↔ Apart (product p) E :=
    (y.test (t p) (u p)).trans (e.toIso.pull _ _)
  obtain ⟨b,_,_,j⟩ := detect planeE (fun i => (p i).valid) ((iff p).mp ok) (p i).ray
  refine ⟨b,fun q same => (iff q).trans ?_⟩
  have eq : ∀ j, j ≠ i → (p j).plane = (q j).plane :=
    fun j n => congrArg Arms.Point.plane (same j n)
  exact (j (fun a => (q a).plane) _ (q i).valid (q i).ray eq).trans (q i).ray.tests

end
end FastLDMI.Global.Finder
