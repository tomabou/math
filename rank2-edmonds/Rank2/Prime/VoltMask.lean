import Rank2.Prime.VoltFirst

/-! Build the mask of the consistent prefix from the priority order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}


def past (μ : Fin m → ℕ) (n : ℕ) : Set (Fin m) := {i | μ i < n}

def avoid (d n : ℕ) (i j : Fin m) : Code (Live d m) Flag :=
  either (.le (.number n) (.number j.val)) (ne (.addr i) (.atIdx (ord d m) j))

def mark (d n : ℕ) (i : Fin m) : Code (Live d m) Flag :=
  opposite (Frag.every (avoid d n i))

def mask (d m n : ℕ) : Code (Live d m) (Mask m) := .tab (mark d n)

theorem avoid_ok (hr : Ready g h z W) (ht : (2:K) = 0) (f : Fin m → K)
    (p q σ τ : Fin m → Fin m) (n : ℕ) (i j : Fin m) :
    Tests g (avoid d n i j) ((((z,W),p,q),σ,τ),f) (n ≤ j.val ∨ i ≠ σ j) 512 (roof 512 h) := by
  apply Atomic.test (low hr ht f p q σ τ)
  · simp only [avoid,either,ne,opposite,Bridge.Scene.same,both,ord,Code.atIdx,cap]; decide
  rw [avoid,val_either,val_le,val_number,val_number,decide_eq_true_eq,ne_iff]; rfl

def maskW (m : ℕ) := m*(m*(512+2)+1+2+2)

theorem mask_ok (hr : Ready g h z W) (ht : (2:K) = 0) (ho : Order W o σ τ μ)
    (f : Fin m → K) (p q : Fin m → Fin m) (n : ℕ) :
    Billed T g h 1 (mask d m n) ((((z,W),p,q),σ,τ),f) (Cut.included (past μ n)) := by
  apply Billed.first T (w := maskW m) (l := roof 512 h) _ _ (T.static (by decide))
  · apply Cut.tab_mask
    intro i
    have hh := (Tests.every (avoid_ok hr ht f p q σ τ n i)).opposite
    rw [Fintype.card_fin] at hh
    apply hh.iff
    constructor
    · intro h
      by_contra he
      apply h
      intro j
      by_cases hi : i = σ j
      · left
        change ¬ μ i < n at he
        rw [hi,ho.slot] at he
        exact le_of_not_gt he
      exact Or.inr hi
    intro hi h'
    obtain ⟨j,rfl⟩ := ho.onto i
    change μ (σ j) < n at hi
    rw [ho.slot] at hi
    exact hi.not_ge ((h' j).resolve_right (fun e => e rfl))
  apply le_trans _ T.work
  unfold maskW area allowance
  nlinarith [Nat.zero_le m,Nat.zero_le (m*m)]

abbrev Prefix (d m : ℕ) := Both (Live d m) (Mask m)
def localW (d m : ℕ) : Code (Prefix d m) (TableW m) := .seq .fst (world d m)
def localP (d m : ℕ) : Code (Prefix d m) (Track m) := .seq .fst (col d m)
def localF (d m : ℕ) : Code (Prefix d m) (Point m) := .seq .fst (level d m)
def keptF (d : ℕ) (i j : Fin m) : Code (Prefix d m) Flag :=
  both (.atIdx .snd i) (.atIdx .snd j)
def adjacent (d : ℕ) (i j : Fin m) : Code (Prefix d m) Flag :=
  Atomic.edge (localW d m) (.addr i) (.addr j)
def inducedF (d : ℕ) (i j : Fin m) := both (keptF d i j) (adjacent d i j)

theorem kept_ok (x : Live d m K) (A : Set (Fin m)) (i j : Fin m) :
    val (keptF d i j) (x,Cut.included A) = true ↔ A i ∧ A j := by
  rw [keptF,val_both,val_atIdx,val_atIdx]
  exact and_congr (Cut.mem_included ..) (Cut.mem_included ..)

end Voltage

end Scan

end Rank2.Prime
