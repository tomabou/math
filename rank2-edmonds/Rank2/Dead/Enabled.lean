import Rank2.Dead.Target

/-! Apply the index to a changing set of stored equations. -/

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


theorem on_none (h : ∀ α, Success B (l.flat.axis (j,α)) S (enabled l (l.page.active \ E))
    (l.page.own j) none) : Obeys B l E j S := by
  intro e ha hn ho o he α
  have ht := h α e ho
  rw [enabled_eq he (mem_sdiff.mpr ⟨ha,hn⟩)] at ht
  exact ht

theorem on_some (h : Success B a S (enabled l (l.page.active \ E))
    (l.page.own j) (some e)) :
    e ∈ l.page.active ∧ e ∉ E ∧ e ∉ l.page.own j ∧
      ∃ o, l.recs e = some o ∧ ¬ Stops B S a (normal o (l.raw e)) := by
  obtain ⟨ho,hh⟩ := h
  by_cases he : e ∈ l.page.active \ E
  · obtain ⟨ha,hn⟩ := mem_sdiff.mp he
    obtain ⟨o,hr,_⟩ := Page.mem_active.mp ha
    rw [enabled_eq (l:=l) hr he] at hh
    exact ⟨ha,hn,ho,o,hr,hh⟩
  simp only [enabled,ite_eq_right he] at hh
  exact False.elim (hh (idle ..))

theorem kept (hd : Dropped l l') (he : E ⊆ l.page.active)
    (hx : e ∈ E ↔ e ∈ E') : enabled l' E' e = enabled l E e := by
  by_cases h : e ∈ E
  · obtain ⟨o,hr,_⟩ := Page.mem_active.mp (he h)
    obtain ⟨hy,hv⟩ := hd.prior e o hr
    rw [enabled_eq hy (hx.mp h),enabled_eq (l:=l) hr h,hv]
  simp [enabled,mt hx.mpr h,h]

def diff (E E' : Finset T) := (E' \ E) ∪ (E \ E')
theorem diff_out (he : e ∉ diff E E') : e ∈ E ↔ e ∈ E' := by
  simp only [diff,mem_union,mem_sdiff] at he
  tauto

theorem size_diff (E E' : Finset T) :
    (diff E E').card ≤ (E' \ E).card + (E \ E').card := card_union_le ..

theorem dormant_eq {C' : Route m} (hC : C.dead ⊆ C'.dead)
    (he : e ∉ sites (C'.dead \ C.dead)) :
    dormant C' K e = dormant C K e := by
  have h : e.1 ∈ C'.dead ↔ e.1 ∈ C.dead :=
    ⟨fun hh => not_not.mp fun hn => he (sites_mem.mpr (mem_sdiff.mpr ⟨hh,hn⟩)),fun h => hC h⟩
  simp only [dormant,h]

end Lens
end Rank2.Local

