import GMP.Local.Deletion
import GMP.Local.Weights

/-!
# Equations on a positive cut

Vectors are extended by zero. This lets us compare restrictions
without changing any of the coordinate types. We use natural-number
inequalities throughout, including when a cutoff would be negative.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

structure Bright (i : ℕ) (Q : UMP.Selection m) : Prop where
  keep : h.family.keep k i
  seen : ∃ z, h.projected i Q z ≠ 0

theorem Bright.witness {h : FrozenChart G s t k a} (b : h.Bright i Q) : h.Witness i Q :=
  b.seen.elim fun _ nz => h.witness b.keep nz

structure Legal (i : ℕ) (Q : UMP.Selection m) (f : ℕ) (C : SignalSpace n m) : Prop where
  inside : h.InsideSignal i Q C
  killed : h.Killed C
  grade : ∀ x ∈ h.zone i Q, face t C x ≠ 0 → f ≤ h.level x

def LowAt (i f : ℕ) (C : SignalSpace n m) :=
  ∀ x, C x ≠ 0 → h.level x + f ≤ h.day i

def Under (u : ℕ) (C : SignalSpace n m) :=
  ∀ x, C x ≠ 0 → h.level x < u

theorem legal_weight (hi : h.family.keep k i) (Q : UMP.Selection m) (f : ℕ) :
    h.Legal i Q f (h.weight i Q) :=
  ⟨h.weight_inside _ _,h.kill_weight hi Q,fun x m nz => (nz (h.null x m)).elim⟩

theorem exposed_regular (nz : h.projected i Q z ≠ 0) :
    Pf.value t ((h.zone i Q).erase z) ≠ 0 := by
  obtain ⟨_,m,v⟩ := h.projection nz
  rwa [weight,Pf.co,ite_eq_left m] at v

theorem zero_low (hi : h.family.keep k i) (nz : h.projected i Q z ≠ 0)
    (v : h.Legal i Q f C) (zero : C z = 0) : h.LowAt i f C := by
  have here (x) (n : C x ≠ 0) : x ∈ (h.zone i Q).erase z :=
    mem_erase.mpr ⟨fun e => n (e.symm ▸ zero),v.inside x n⟩
  intro x n
  obtain ⟨y,m,ne,small⟩ := Pf.remainder (history_core _ h.ok).bi
    (h.exposed_regular nz) here n
  have upper := h.two_more hi nz (here x n) m small
  have lower := v.grade y (mem_of_mem_erase (mem_of_mem_erase m)) ne
  omega

end GMP.Panels.FrozenChart
