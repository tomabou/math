import NR15.Wade.Trace

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

structure Duo (e : Fin m ↪ Fin n) (D : Plate F n) (E : Plate F m) (L : Set (Fin m)) : Prop where
  pin : ∀ i ∈ L, D.pin (e i) = e (E.pin i)
  scalar : ∀ i ∈ L, D.scalar (e i) = E.scalar i
  next : ∀ i ∈ L, Bridge e (D.old (e i)) (E.old i)

theorem duo (d : D.Points h (e '' L)) (g : E.Points h' L)
    (z : ∀ i ∈ L, Bridge e (h (e i)) (h' i)) :
    Duo e D E L := by
  refine ⟨?_,?_,fun i m => (z i m).earlier (d.from_old _ ⟨i,m,rfl⟩) (g.from_old _ m)⟩
  · intro i m
    have o := ((z i m).last (g.exists_at i m)).1
    rw [g.head _ m,d.head _ ⟨i,m,rfl⟩] at o
    exact Fin.ext (o.fixed.mpr rfl)
  intro i m
  exact (d.coeff _ ⟨i,m,rfl⟩).symm.trans
    (((z i m).last (g.exists_at i m)).2.trans (g.coeff _ m))

theorem Duo.region (z : Duo e D E L)
    (h : ∀ i ∈ centers D.pin (e '' L), D.cell i ⊆ e '' L)
    (h' : ∀ i ∈ centers E.pin L, E.cell i ⊆ L)
    (m : j ∈ centers E.pin L) :
    e j ∈ centers D.pin (e '' L) ∧ D.cell (e j) = e '' E.cell j := by
  have a : e j ∈ centers D.pin (e '' L) :=
    ⟨⟨j,m.1,rfl⟩,(z.pin _ m.1).trans (congrArg e m.2)⟩
  refine ⟨a,Set.ext fun i => ⟨fun t => ?_,?_⟩⟩
  · obtain ⟨k,y,rfl⟩ := h _ a t
    exact ⟨k,e.injective ((z.pin _ y).symm.trans t),rfl⟩
  rintro ⟨k,y,rfl⟩
  exact (z.pin _ (h' _ m y)).trans (congrArg e y)

end NR15.Wade
