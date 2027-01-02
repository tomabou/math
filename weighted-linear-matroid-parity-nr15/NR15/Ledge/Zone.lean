import NR15.Tangent.Retain
import NR15.Jetty.Gap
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

def Reach (f : Replace.Packet F) (d : ℕ) (Z : Set (Fin n)) (r k : ℕ) (i : Fin n) :=
  ∃ j o, Jetty.Gap f (rowBits n d) (· ∈ Z) r k j o i

theorem Reach.free (w : Reach f d Z r k i) (m₀ : Marked n f U) : Disjoint (P k) Z := by
  obtain ⟨j,o,v⟩ := w
  have t := m₀.sorted.nested (Nat.zero_le _) (v.order.trans v.next).le v.good v.first v.last
  exact Set.disjoint_left.mpr fun _ h => v.clean _ (t h)

theorem Reach.move (w : Reach f d Z r k i) (m₀ : Marked n f U)
    (a₀ : z ∈ P k) : Reach f d Z r k z := by
  obtain ⟨j,o,v⟩ := w
  have h := v.next.trans v.good
  have p := v.order.trans h
  have t := m₀.sorted.nested (Nat.zero_le _) v.order.le h v.first v.mid a₀
  have u := m₀.sorted.nested (Nat.zero_le _) v.next.le v.good v.mid v.last t
  refine ⟨j,o,v.order,v.next,v.good,a₀,t,u,v.clean,?_,v.dark⟩
  have h₁ := Logbook.rank m₀ p v.first a₀
  have h₂ := Logbook.rank m₀ h v.mid t
  have g₁ := up v.first p
  have g₂ := up v.mid h
  have g₃ := up a₀ p
  have g₄ := up t h
  have m := v.long
  omega

def Good (f : Replace.Packet F) (d : ℕ) (Z : Set (Fin n))
    (pay cap : Fin n → ℕ) (k : ℕ) (i : Fin n) :=
  3 < above f i f.1 k ∧ Reach f d Z (pay i) k i ∧ Logbook.count f i k + 3 ≤ cap i

def Exact (f : Replace.Packet F) (d : ℕ) (Z : Set (Fin n))
    (pay cap : Fin n → ℕ) (u : NR15.Flag.Aux.Log) :=
  ∀ k < f.1, ∀ i ∈ Old.area n f k, Admits f u k i ↔ Good f d Z pay cap k i


end NR15.Ledge
