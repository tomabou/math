import NR15.Crag.Relation

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crag

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge

open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

variable {R : Refill.File F} {L : Set (Fin n)} {D : Plate F n}
  {u v : Fin n → Fin n → F} {φ : Ext F (Fin n → F) →ₗ[F] F}
open NR15.Lith

theorem rate (z : Isle R r A φ k L j D v) (m : i ∈ L)
    (q : Quotes.Exact n x R.table.2) (s : Pile.Sums i.val (x.2 i.val))
    (e : Level.Own x n) (h : TrueDepth (x.2 i.val)) (a₀ : Relation x R i a (k+1)) :
    Slice.wage x (a+1) i.val = D.price i := by
  rw [Slice.wage,source_rate s e,← q i,buried_cash s a₀.pos,a₀.cost h,(z.past i m).2,
    original_eq _ _ _ (z.points.from_old _ m),buried_step i (z.points.exists_at i m),
    z.points.head i m,originalPrice]
  change D.price i + adjust i.val (D.pin i).val (R.pile n (k+1) i).top.1 + _ - _ = _
  omega

end NR15.Crag
