import Rank2.Probe.Ask
import Rank2.Retain.Pass
import Rank2.IndexTree.List
/-! Targets of growth and crossing probes. A disabled target has
a zero column, so it cannot be selected. -/


set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

namespace Lens
variable {E E' : Finset (Line m)} {z : Fin d → K} {V V' : Line m → Line m → K}
  {a₀ b₀ y₀ : Index m K} {R : Fin (2*m) → Fin (2*m) → Fin (2*m)}
  {P₀ : ℕ[X]} {label : Fast.Labels d (2*m)}
open Internal Code


def dormant (C : Route m) (K : Type) [Field K] (e : T) : T → K :=
  if e.1 ∈ C.dead then Pi.single e 1 else 0

def enabled (l : Log m K) (E : Finset T) (e : T) : T → K :=
  if e ∈ E then (normals l ∅).col e else 0

theorem enabled_eq (he : l.recs e = some o) (ha : e ∈ E) :
    enabled l E e = normal o (l.raw e) := by
  rw [enabled,ite_eq_left ha]; funext i
  exact on_record he (notMem_empty _) i

theorem idle (B : Mid m K) (S : Area m) (a : T → K) : Stops B S a 0 := by
  rw [stops_iff]; simp [dotProduct]

theorem off_entry (B : Mid m K) (C : Route m) (i : Fin (2*m)) (e : T) :
    outgoingTable B (dormant C K) i e =
      if e.1 ∈ C.dead then B ((Square.equiv m).symm i) e else 0 := by
  simp only [outgoingTable,of_apply,dormant]
  split
  · simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  simp

theorem on_entry (B : Mid m K) (he : l.recs e = some o) (ha : e ∈ E) (i : Fin (2*m)) :
    outgoingTable B (enabled l E) i e =
      B ((Square.equiv m).symm i) o.ends.l - l.raw e * B ((Square.equiv m).symm i) o.ends.r := by
  simp only [outgoingTable,of_apply,enabled_eq he ha,Matrix.mulVec,dotProduct,normal,mul_sub,
    sum_sub_distrib,mul_ite,mul_zero,mul_one]
  simp [mul_comm]

def sites (S : Area m) := S ×ˢ (univ : Finset (Fin 2))

@[simp] theorem sites_mem : e ∈ sites S ↔ e.1 ∈ S := by simp [sites]
@[simp] theorem sites_count (S : Area m) : (sites S).card = 2*S.card := by simp [sites,mul_comm]

theorem off_none (h : ∀ α, Success B (H.axis (j,α)) S (dormant H.toRoute K)
    (sites S) none) : Exhausted B H j S := by
  intro e he he' α
  simpa only [dormant,ite_eq_left he] using h α e (mt sites_mem.mp he')

theorem off_some (h : Success B a S (dormant C K) (sites S) (some e)) :
    e.1 ∈ C.dead ∧ e.1 ∉ S ∧ ¬ Stops B S a (Pi.single e 1) := by
  obtain ⟨he,hs⟩ := h
  unfold dormant at hs
  split at hs
  next ht => exact ⟨ht,mt sites_mem.mpr he,hs⟩
  exact False.elim (hs (idle ..))

end Lens
end Rank2.Local

