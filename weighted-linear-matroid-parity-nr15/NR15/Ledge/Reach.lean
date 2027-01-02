import NR15.Ledge.Risk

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


variable (c : Catalog n x f) (w : Level.Sound n x)
include c w
theorem reaches (p : k < U) (q : i ∈ P k) :
    Reach f d Z r k i ↔ second x d Z i + r < at₀ k := by
  constructor
  · rintro ⟨j,o,u⟩
    obtain ⟨z,m,e,b⟩ := u.dark
    have y := u.next.trans u.good
    have s := (safe (Z:=Z) c w u.good u.last).mp <|
      Set.disjoint_left.mpr fun _ => u.clean _
    have l := (location c w u.good u.last z).mp m
    have a := le_of_not_gt <| mt (location c w y u.mid z).mpr b
    have b₀ := (small (d:=d) (z:=z) (by simpa [rowBits] using e) (s.trans_lt l)).trans a
    have g₀ := up q p
    have g₁ := up u.mid y
    have t := u.long
    omega
  intro u
  have s := (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) u).trans (c.bound p q)
  obtain ⟨z,t,y,v⟩ := split s
  obtain ⟨j,h,m,g⟩ := c.row i s
  obtain ⟨o,b,d₀,e⟩ := c.row i (y.trans (v.trans_lt s))
  have a := up q p
  have a₁ := up m h
  have a₂ := up d₀ b
  refine ⟨j,o,(Logbook.before q m p h).mp (by omega),
    (Logbook.before m d₀ h b).mp (by omega),b,q,m,d₀,?_,by omega,z,?_,?_,?_⟩
  · exact fun _ r => Set.disjoint_left.mp ((safe c w b d₀).mpr e.ge) r
  · exact (location c w b d₀ z).mpr (e.trans_lt y)
  · simpa [rowBits] using t
  · exact mt (location c w h m z).mp (not_lt.mpr (v.trans g.symm).le)



end NR15.Ledge
