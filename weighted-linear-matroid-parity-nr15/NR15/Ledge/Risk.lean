import NR15.Ledge.Zone

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ledge

open NR53 NR15.Root.High NR15.Root.High.Logbook
open Finset NR53.Skew NR53.Wedge NR53.Phys NR53.Phys.Bands
open NR53.Front NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR15.Tangent NR15.Jetty
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k j o l a b t d s r : ℕ}
  {x y : Cabinet F} {f g h : Replace.Packet F} {i z : Fin n}
  {e : Fin m ↪ Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ}
  {u : NR15.Flag.Aux.Log} {σ : Fin n → Fin m}
  {fee v : Fin m → ℕ}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
local notation "U" => Prod.fst f
local notation "C" => Logbook.count
local notation "L" => above f
local notation "gp" => Jetty.Gap f (rowBits n d) (· ∈ Z)
set_option maxHeartbeats 1000000
open NR53.Phys.Bands.Level (boundary depth)
local notation "bd" => fun (z : Fin n) => boundary x i.val z.val
local notation "D" => depth x
local notation "at₀" => above f i U


def risk (x : Cabinet F) (Z : Set (Fin n)) (i : Fin n) := Z.toFinset.sup (fun z : Fin n => boundary x i.val z.val)
def edge (x : Cabinet F) (d : ℕ) (Z : Set (Fin n)) (i : Fin n) :=
  insert (depth x i.val) ((Finset.univ.filter fun z : Fin n =>
    z.val < d ∧ risk x Z i < boundary x i.val z.val).image (fun z : Fin n => boundary x i.val z.val))
def second (x : Cabinet F) (d : ℕ) (Z : Set (Fin n)) (i : Fin n) :=
  (edge x d Z i).min' (Finset.insert_nonempty _ _)

theorem small (a : z.val < d) (b : risk x Z i < boundary x i.val z.val) :
    second x d Z i ≤ boundary x i.val z.val :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,a,b⟩,rfl⟩))

theorem split (a : second x d Z i < D i.val) :
    ∃ z : Fin n, z.val < d ∧ risk x Z i < boundary x i.val z.val ∧
      boundary x i.val z.val = second x d Z i := by
  have h : second x d Z i ∈ edge x d Z i := min'_mem (edge x d Z i) (Finset.insert_nonempty _ _)
  obtain ⟨z,h,p⟩ := mem_image.mp ((mem_insert.mp h).resolve_left a.ne)
  exact ⟨z,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,p⟩

variable (c : Catalog n x f) (w : Level.Sound n x)
include c w
theorem location (p : k < U) (q : i ∈ P k) (z : Fin n) :
    z ∈ P k ↔ at₀ k < boundary x i.val z.val := by
  have t := c.group w.own w.order p q
    ((c.position p q).trans (Level.head_eq w (c.bound p q).le).symm)
  rw [t]
  exact Level.cell_iff w.own w.order (t ▸ q)

theorem safe (p : k < U) (q : i ∈ P k) :
    Disjoint (P k) Z ↔ risk x Z i ≤ at₀ k := by
  rw [Set.disjoint_left,risk,Finset.sup_le_iff]
  simp only [Set.mem_toFinset,location c w p q]
  exact ⟨fun h z v => le_of_not_gt fun t => h t v,fun h _ b r => (h _ r).not_gt b⟩


end NR15.Ledge
