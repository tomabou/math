import NR53.BindUpdate
import NR53.HistoryAppend
import NR53.HistoryLower

/-! Simultaneous formation. A new page and a selector header fit into the same private two-address interval even when every part acts at once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}
variable [Fintype H]
open Recovery.Pins
variable [Fintype U] {G : R.Resolution} {C : Mem Card} {g : Grid F} {w : Mem F} {l : Mem Pointer}
  {z : Fin n → F} {A : Form F (Fin n → F)} {idx off : ℕ}
namespace Bind
variable {x : Bind F}
variable (d : Survey.Matches x.1 R ({i | G.together (R.ofAxis pin) i}) pin γ (fun j => (((fun j => x.slot (R.hub j).val)) j).head.1))
  (t : RowStep G (R.ofAxis pin) pin γ Q π ρ τ (x.cards pin.val) x.2.2.2.2 x.coeff A z)
  (b : Formed q R ({i | G.together (R.ofAxis pin) i}) γ pin Q π τ Y ((fun j => x.slot (R.hub j).val)) x.pages (takenPages x.2.1))
  (keyGood : modeKey M R γ ({i | G.together (R.ofAxis pin) i}) pin ((fun j => x.slot (R.hub j).val)) (x.1.keyAt x.1.hits pin.val))
include d t b keyGood

set_option maxHeartbeats 1200000 in
theorem full_entry (pos : 0 < x.2.1.1) (lim : n ≤ 4 * (massOf M + p + 1)) (nam : p ≤ n)
    (wide : Front.wideAt x.2.2.1 pin.val = true) (u : x.bigger pin.val = true)
    (yes : x.1.stays pin.val = true → b.Same (R.ofAxis pin) ∧ R.hub (R.ofAxis pin) = pin)
    (no : x.1.stays pin.val ≠ true → b.start) :
    Entry q (rangeOf R ({i | G.together (R.ofAxis pin) i}) γ pin) (spanLog R ({i | G.together (R.ofAxis pin) i}) γ pin Y) (mount G (R.ofAxis pin) pin z A Q) pin ρ τ
      (x.slots pin.val) x.pages (takenPages x.result) := by
  have p₀ : (R.ofAxis pin) ∈ ({i | G.together (R.ofAxis pin) i}) := G.eqv.refl _
  have le := belongs d pin
  obtain ⟨e,r⟩ := x.records le
  rw [d.len] at e r
  have add := x.extend le pos
  rw [at_slot d,change,ite_eq_left wide,ite_eq_left u]
  by_cases s : x.1.stays pin.val = true
  · obtain ⟨f,g⟩ := yes s
    rw [ite_eq_left s]
    by_cases v : x.1.mixed pin.val = true
    · rw [ite_eq_left v]
      obtain ⟨l,h⟩ := continuing d s g
      have bad := mt (Survey.mixed_iff d p₀).mpr (Bool.ne_false_iff.mpr v)
      have ent := t.append f g l (fun j _ => h j) keyGood nam bad e x.fresh (update d g) r
      rw [g] at ent
      exact ent.keep (fun _ _ => rfl) add
    rw [ite_eq_right v]
    have ent := t.still f g ((Survey.mixed_iff d p₀).mp (Bool.eq_false_iff.mpr v))
    rw [g] at ent
    exact ent.keep (fun _ _ => rfl) x.protect
  rw [ite_eq_right s]
  have ent := t.begin_class b (no s) lim nam keyGood (fun j _ => new_links d s j) e x.fresh
  exact ent.keep (fun _ _ => rfl) (fun _ h => add (Set.mem_insert_of_mem _ h))

end Bind

end NR53.Packing
