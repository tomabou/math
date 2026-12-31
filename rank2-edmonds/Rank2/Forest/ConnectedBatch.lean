import Rank2.Forest.ConnectedScan
import Rank2.Forest.BalancedVault
import Rank2.Forest.Serial

/-!
# Charged parallel construction of positive connected witnesses
The returned tuple contains compressed displacements, one per selected
tree, and no copied ambient table.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Screening Code Run Polynomial
open scoped Classical

variable {A : Wire} {H K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p d w c h : ℕ} {cost : ℕ → ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K} {z : Fin d → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)}
    {r : Catalogue d m} {D ε : ℝ} {P : ℕ[X]} {F : Atlas m H}
    {U : Finset H} {f : U → Fin p}

def constructors (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (F : Atlas m H) (U : Finset H) (f : U → Fin p) :=
  fun i : U => produce Z q r (F.tree i.val) (f i)

def key (F : Atlas m H) (i : U) := (F.tree i.val).root.val

abbrev Storage (F : Atlas m H) (U : Finset H) :=
  Vault (fun i : U => Defect (size F i.val)) (fun i => Point (size F i.val))
    (serial (key (U:=U) F))

def pack (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (F : Atlas m H) (U : Finset H) (f : U → Fin p) :
    Flow A (fun j : Storage F U => Both A j.wire) :=
  (Flow.balanced (constructors Z q r F U f) (serial (key (U:=U) F))).retain

def picked (g : Gauge K) (c : ℕ) (F : Atlas m H) (U : Finset H) (f : U → Fin p)
    (C : Mid m K) (R : EntryTable m p K) (a : A K) (j : Storage F U)
    (b : Both A j.wire K) :=
  b.1 = a ∧ Stored g (fun i : U => Issued g c (F.tree i.val) C R (f i)) j b.2

def invoices (F : Atlas m H) (D ε : ℝ) (w : ℕ) (i : H) := buildFee D ε (size F i) w

theorem packed (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hf : ∀ i : U, Representative (F.tree i.val) C (R*v) R (f i))
    (hn : ∀ i : U, ¬Vanishes ((F.tree i.val).predicted C (R*v)) C (R*v) (F.set i.val) 0) :
    Arrives g (pack Z q r F U f) a (picked g c F U f C R a)
      (∑ i ∈ U, invoices F D ε w i) (P.eval (c+h+d+m)) := by
  have ht := Arrives.balanced (f := constructors Z q r F U f)
    (bill := fun i : U => invoices F D ε w i.val)
    (P := fun i : U => Issued g c (F.tree i.val) C R (f i))
    (fun i => produced hr hq hz hg (hf i) (hn i)) (serial (key (U:=U) F))
  rw [sum_serial,Finset.sum_coe_sort] at ht
  exact ht.retain

def columns (F : Atlas m H) [Fintype H] (hc : Charge.Covers F)
    (s : Pointers F.active p) (U : Finset H) :=
  fun i : U => s.column (F.tree i.val) (hc.inside i.val)

variable [Fintype H] {hc : Charge.Covers F} {s : Pointers F.active p}
    {y : Reply H} {single : Bool}

theorem selected (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hs : s.Valid R) (hv : F.Valid C (R*v) R) (hu : ∀ i ∈ U, F.selected i = true)
    (hy : Correct single (size F) (label F C (R*v)) U y) :
    Arrives g (pack Z q r F y.chosen (columns F hc s y.chosen)) a
      (picked g c F y.chosen (columns F hc s y.chosen) C R a)
      (∑ i ∈ y.chosen, invoices F D ε w i) (P.eval (c+h+d+m)) := by
  refine packed hr hq hz hg ?_ (fun i => found hy _ i.property)
  intro i
  have hsel := hu i.val (hy.tested (hy.found i.property))
  exact represent hs
    ⟨fun _ h => hv.live _ (hc.inside _ _ h),hv.oriented i.val⟩
    (hv.line ⟨i.val,hsel⟩) (hc.inside _)

end Rank2.Forest.Inner
