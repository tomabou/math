import NR15.Ledge.Reach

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


def cutoff (x : Cabinet F) (d : ℕ) (Z : Set (Fin n)) (pay cap : Fin n → ℕ) (i : Fin n) :=
  max 4 (max (second x d Z i + pay i + 1) (depth x i.val + 2 - cap i))

theorem exact_of (c : Catalog n x f) (w : Level.Sound n x)
    (p : ∀ i : Fin n, u.2 i.val = cutoff x d Z pay cap i) :
    Exact f d Z pay cap u := by
  intro k b i m
  rw [Admits,p,cutoff,Good,reaches c w b m]
  have t := (up m b).trans (c.height i)
  omega


end NR15.Ledge
