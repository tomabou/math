import NR53.WindowCash
import NR53.UncutResetDirect
import NR53.PrefixRounds
import NR53.FleetPiece

/-! An empty exchange at arrival creates a complete new index. Only the stack headers, the base tableau and the selection are needed to prepare it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {Z : I → Depot F} {D : I → ℝ}
open Packing Ordinary 
variable {y : Routine F} {Y : I → Routine F} {L₀ : Prices r h}
  {l u : Answer} {v₀ : Addr} {B₀ : Tableau F} {d₀ : IndexStack F}

def basePrice (z : Depot F) (x : Tableau F) : Tableau F :=
  (x.1,leaf (control z))
def destination (y : Routine F) := (send y.1.1.1).2.1
def arrival (y : Routine F) := basePrice (destination y) y.1.1.2.1

theorem prices_after (a : Genuine A w L₀ J S l (z,B₀,v₀) d₀) (q : Rounds.Summed z) :
    Full A w L₀ J S l (z,basePrice z B₀,v₀) d₀ := a.exact (leaf_exact q)

end Window
end

/-! Validity of the empty exchange at a reachable destination and its new reading request. -/
section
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

theorem landed (a₀ : Rounds.Summed key) :
    Full A W E J S l ((send Z).2.1,Window.arrival R₁,c) (advanceAll R₁.1).2 := by
  have q := (full_move b v g h lim).2.toGenuine
  exact Window.prices_after (B₀:=(advanceAll R₁.1).1.2) q (summed_move b v g h lim a₀)

end

/-! Reconstruct a full ledger on the stationary basis, without maintaining a library of all intermediate matrices during a long move. -/
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {Z : I → Depot F} {D : I → ℝ}
open Packing Ordinary 
variable {y : Routine F} {Y : I → Routine F} {L₀ : Prices r h}
  {l u : Answer} {v₀ : Addr} {B₀ : Tableau F} {d₀ : IndexStack F}

/-! Use the deterministic unweighted solver and recovery routine on the stationary rebuild. The current bases are represented by the same masks. -/
section
variable {k : ℕ} {d₁ : Reader F}
open Recovery.Extract Substitute.Pool

def licensed (a : Reading F) :=
  ∃ (h : ℕ) (A : Mat F a.rows a.pairs) (w : Fin a.pairs → ℤ)
    (P : Prices a.rows h), a.Fits A w P

structure Solver (k : ℕ) (δ : ℝ) (d : Reader F) : Prop where
  valid : ∀ (a : Reading F) {h : ℕ} {A : Mat F a.rows a.pairs} {w : Fin a.pairs → ℤ}
    {P : Prices a.rows h}, a.Fits A w P → Report k a.plan A w P (d a)
  paid : Paid F (fun u : {a : Reading F // licensed a} => u.val)
    (fun u => d u.val) (fun u => Reading.bill k δ u.val)

end

end Window
end

end NR53.Branched
