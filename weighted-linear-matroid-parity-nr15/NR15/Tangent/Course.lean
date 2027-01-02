import NR15.Wade.Complete
import NR15.Root.HiSheltered
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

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
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}

structure Course (e : Fin m ↪ Fin n) (f g : Replace.Packet F) (k l : ℕ) : Prop where
  left : k < f.1
  right : l < g.1
  zone : Old.area n f k = e '' Old.area m g l
  count : ∀ i ∈ Old.area m g l, count f (e i) k = count g i l
  pin : Spans e (f.2.1.2 k).1 (g.2.1.2 l).1
  steps : (f.2.1.2 k).2.2.2.1.toNat = (g.2.1.2 l).2.2.2.1.toNat
  col : ∀ i ∈ Old.area m g l, (item f k (e i).val).2.2 = (item g l i.val).2.2

namespace Course
variable (v : Course e f g k l)
include v

theorem mem : e i ∈ P k ↔ i ∈ Q l := by
  rw [v.zone]
  exact ⟨fun ⟨_,d,r⟩ => e.injective r ▸ d, fun h => ⟨i,h,rfl⟩⟩

theorem here (u : i ∈ Q l) :
  Spans e (item f k (e i).val).1 (item g l i.val).1 ∧
  (item f k (e i).val).2 = (item g l i.val).2 :=
  ⟨v.pin,Prod.ext v.steps (v.col _ u)⟩

theorem after {g' : Replace.Packet F} (w : Coupled m g g' l o) (q : (Q l).Nonempty) :
  Course e f g' k o := by
  have a (j : Fin m) (h : j ∈ Old.area m g' o) : j ∈ Q l := w.area.symm ▸ h
  obtain ⟨j,t⟩ := q
  have y := w.data j t
  refine ⟨v.left,w.right,v.zone.trans (congrArg (Set.image e) w.area),fun j m =>
    (v.count j (a j m)).trans (w.count j (a j m)),?_,?_,?_⟩
  · have Y : (g.2.1.2 l).1 = (g'.2.1.2 o).1 := congrArg (fun r : Entry F => r.1) y
    rw [← Y];exact v.pin
  · exact v.steps.trans (congrArg (fun r => r.2.1) y)
  exact fun j m => (v.col j (a j m)).trans (congrArg (fun r => r.2.2) (w.data j (a j m)))


end Course

end NR15.Tangent
