import Rank2.Forest.Weights

/-! Preservation of old discrepancies, genuine terminal pointers
and all previous certificates in one list of tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {A D : Wire} {a : A K} {b : D K} {r : Registers A s d n}
    {q : Handler m n p s.delay}

namespace Lane
variable {i : Fin m → Fin 2}

def guards (s : Lane m p) (i : Fin m → Fin 2) :=
  s.Y.guards i ++ (s.book.guards ++ s.berth.pins.guards)

theorem clear (hs : Sitting f j s g c u h z x L C R v l)
    (hi : Clear (Board.place C R v l.u).read (s.Y.guards i)) :
    Clear (Board.place C R v l.u).read (s.guards i) :=
  clear_append.mpr ⟨hi,clear_append.mpr ⟨Archive.retained.mpr hs.good.reserve.valid,
    Pointers.clear_iff.mpr hs.good.safe.pointers⟩⟩

omit [DecidableEq K] in
theorem recovered (hi : Clear (Board.place C R v l.u).read (s.guards i)) :
    s.Y.Compatible C R v ∧ s.book.Valid C R l.u ∧ s.berth.pins.Valid R := by
  obtain ⟨h₁,h⟩ := clear_append.mp hi
  obtain ⟨h₂,h₃⟩ := clear_append.mp h
  exact ⟨Memory.saved h₁,Archive.retained.mp h₂,Pointers.clear_iff.mp h₃⟩

theorem size (hs : Sitting f j s g c u h z x L C R v l) (i : Fin m → Fin 2) :
    Circuit.weight (s.guards i) ≤ 360000*m := by
  have ha := hs.good.reserve.archive.weight hs.good.reserve.origin
  have hb := s.Y.weight_le i
  have hc := s.berth.pins.weight_le
  unfold guards
  rw [weight_append,weight_append]
  omega

end Lane

namespace Rates
open Retry Allowance
variable (f : Rates) (j : Design m n p)

def fuel (m : ℕ) := levels m + 1

theorem fuel_le (m : ℕ) : 2*m ≤ 2^fuel m := by
  rw [fuel,pow_succ']
  exact Nat.mul_le_mul_left _ (levels_bound m)

def speed (f : Rates) (m : ℕ) :=
  fuel m + 2 + 1 + boost f.η f.merge (span f m) (span f m)

def prices : Prices :=
  ⟨128*Circuit.overhead*(span f m*(f.charge j+2)) + f.c*j.w,
    clock (f.speed m) (span f m) + f.c*j.rate⟩

theorem fetch_bound (t : ℕ) : f.costAt j t ≤ f.c*j.w + t*(f.c*j.rate) := by
  have he : t/j.step*j.w ≤ t*j.rate := by
    calc
      _ ≤ t/j.step*(j.step*j.rate) := Nat.mul_le_mul_left _
        (j.terms.first.trans (Nat.mul_le_mul_right _ j.terms.band))
      _ ≤ t*j.rate := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  unfold costAt getW Stripe.steps
  rw [add_comm _ 1,mul_add,mul_one,add_mul,mul_assoc,
    Nat.mul_left_comm t]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

theorem pays :
    Pays (f.prices j) (f.speed m) (span f m) (f.charge j) (f.costAt j) := by
  refine ⟨Nat.le_add_right ..,Nat.le_add_right ..,fun t => ?_⟩
  exact (f.fetch_bound j t).trans
    (Nat.add_le_add (Nat.le_add_left ..) (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)))

end Rates
end Rank2.Forest.Epoch
