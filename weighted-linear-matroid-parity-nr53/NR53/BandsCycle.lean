import NR53.BandsSeed
import NR53.BandsRestart
import NR53.RestartFee
import NR53.LedgerInitialPay

/-! The exact output cabinet of a cycle has ordered pivots. The movement before its exchange preserves the same invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)

open Ordinary Packing
variable {l : Answer} {c : Addr} {x : Tableau F} {d₀ : IndexStack F}
variable (g : Full A (fun i => a i.val) (readTree m t) J S l (key,x,c) d₀)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include g h lim
local notation "E" => readTree m (tree Z)
open Substitute.Pool
variable {opt : ℕ × ℕ × Bool} {k : ℕ} {δ : ℝ} {d : Reader F}
local notation "R₁" => ((((Z,x,c,l),d₀),opt) : Routine F)

theorem anchor_move (a₀ : anchored key) : anchored (send Z).2.1 := by
  obtain ⟨n,U,H,v₀,e,D₀,R,P,f₀,m,g₀,c⟩ := prepared b v g.ready h lim
  have j := Front.walk (c.stacked (extent Z))
  have e := j.finished.2.2
  change (run (prepare Z) (extent Z)).1.1.1.1.1 = (prepare Z).1.1.1.1 at e
  have l : Phys.Bands.Ordered (prepare Z).1.1.1.1.1 (start (prepare Z) (extent Z)) := a₀
  rw [c.length] at l
  unfold anchored
  rw [show (send Z).2.1.1.1.1.1.1 = n from (congrArg Prod.fst e).trans c.length]
  have t := l.walk j
  exact t

end NR53.Branched
