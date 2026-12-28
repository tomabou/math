import GMP.Local.Allowance

/-!
# The last operation in a short correction

Either there is no contribution, or a single original coordinate
multiplies a direct unit or a child exposure.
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

abbrev Focus (n m : ℕ) := Option (Node n m × SignalSpace n m)

noncomputable def applyFocus (z : Node n m) (C : SignalSpace n m) : Focus n m → Bit
  | none => 0
  | some (x,R) => C x * h.gauge z R

def turning (i : ℕ) (Q : UMP.Selection m) (f j : ℕ) :=
  j ∈ h.children i ∧ h.used Q j ∧ h.target j Q + f = h.day i ∧ h.target j Q < h.target i Q

inductive Factor (i : ℕ) (Q : UMP.Selection m) (f : ℕ) : Focus n m → Prop
  | skip (bare : ∀ x, x ∉ h.directSlots i Q f) (stop : ∀ j, ¬ h.turning i Q f j) :
      Factor i Q f none
  | single {x : Node n m} (direct : x ∈ h.directSlots i Q f) :
      Factor i Q f (some (x,atom x))
  | branch {j : ℕ} {x : Node n m} (split : h.turning i Q f j) (read : h.Readable j Q x) :
      Factor i Q f (some (x,h.lifted j Q))

theorem factor_exists (lit : h.Illuminated Q) (i f : ℕ) : ∃ R, h.Factor i Q f R := by
  by_cases raw : ∃ x, x ∈ h.directSlots i Q f
  · obtain ⟨x,hx⟩ := raw
    exact ⟨_,.single hx⟩
  by_cases turn : ∃ j, h.turning i Q f j
  · obtain ⟨j,mj⟩ := turn
    have hj := (h.mem_children.mp mj.1).1
    obtain ⟨p,seat⟩ := h.find_seat hj mj.2.1
    obtain ⟨x,band,one⟩ := h.read_exists lit hj mj.2.1 seat
    exact ⟨_,.branch mj (h.from_band seat band one)⟩
  exact ⟨_,.skip (not_exists.mp raw) (not_exists.mp turn)⟩

theorem turn_slot (turn : h.turning i Q f j) : j ∈ h.childSlots i Q f := by
  obtain ⟨mj,on,eq,_⟩ := turn
  unfold used at on
  exact mem_filter.mpr ⟨mj,by omega,by omega⟩

end GMP.Panels.FrozenChart
