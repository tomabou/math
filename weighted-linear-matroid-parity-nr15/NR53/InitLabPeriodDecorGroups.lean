import NR53.InitLabPeriodSelected
import NR53.RestitchHubs

/-! Transport a local shelf and its previous pivot data onto the same set of child groups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Q R : Fin n → FamilyOut F (Fin n)} {b : Bool}
open Skew.Hubs Wedge.Replay
open Restitch Restitch.Station

namespace Bound

structure Catalog (x : Refill.File F) (root : Fin n → Fin n) : Prop where
  binary : Binary root
  fixed : ∀ i, root (root i) = root i
  mate : ∀ i, root i = i → ∃ k, root k = i ∧ k ≠ i
  priority : Priority x n

structure Decorated (x : Refill.File F) (root : Fin n → Fin n) (o : ℕ)
    (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) (P₀ : FamilyOut F (Fin n))
    (f : Fin n → Fin n) (Q : Fin n → FamilyOut F (Fin n)) : Prop where
  split : Division α f
  closed : Restitch.saturated root α.zone
  raw : Spin.Parallel P₀ (Join Q (centers f α.zone))
  part : ∀ k ∈ centers f α.zone, Status x o k (Reader.part f k)
  shelf : ∀ k ∈ centers f α.zone, Shelf (tones n x.rows) q (x.pile n o) k
    (Reader.part f k) (Q k)
  live : ∀ {i}, i ∈ α.zone → Live x n o i (f i) (q i)

theorem decorated {C : Matrix (Fin n) (Fin n) F} {φ : Fin n → Fin n}
    (t : Tops x C φ π q o α B P₀ f Q)
    (u : StatusAt x o α) (r : Restitch.saturated root α.zone) :
    Decorated x root o α q P₀ f Q :=
  ⟨t.split,r,t.raw,fun _ h => u.part t h,fun _ h => (t.part _ h).shelf,t.live⟩

end Bound

/-! Complete a local active group by inactive binary names without altering any pivot comparisons. -/
namespace Bound.Decorated
variable (e : Decorated x root o α q P₀ f Q) (d : Catalog x root)

include e
theorem center (k : Heads α root f) (t : k ∈ active α root f) : k.val ∈ centers f α.zone :=
  ⟨t,(on t).symm.trans k.property⟩

include d
theorem same_zone (i : Fin n) : group α root f i ∈ α.zone ↔ i ∈ α.zone := by
  by_cases h : i ∈ α.zone
  · rw [on h]
    exact iff_of_true (e.split.inside _ h).1 h
  rw [off h]
  exact iff_of_false (fun u => h (e.closed _ u i (d.fixed i).symm)) h

theorem fixed (i : Fin n) :
    group α root f (group α root f i) = group α root f i := by
  by_cases h : i ∈ α.zone
  · rw [on ((e.same_zone d i).mpr h),on h]
    exact (e.split.inside i h).2
  rw [off (mt (e.same_zone d i).mp h),off h]
  exact d.fixed _

theorem other (k : Heads α root f) : ∃ i, group α root f i = k.val ∧ i ≠ k.val := by
  by_cases h : k.val ∈ α.zone
  · have u := e.center k h
    obtain ⟨i,b,y⟩ := (e.shelf _ u).other
    exact ⟨i,(on (e.split.closed u b)).trans b,y⟩
  have g : root k.val = k.val := (off h).symm.trans k.property
  obtain ⟨i,b,y⟩ := d.mate _ g
  have r : i ∉ α.zone := fun u => h (e.closed i u _ (g.trans b.symm))
  exact ⟨i,(off r).trans b,y⟩

def hubs (e : Decorated x root o α q P₀ f Q) (d : Catalog x root)
    (j : Fin n) (v : Fin n → F) (A : Form F (Fin n → F)) :
    Hubs (family α root f q j v A) (Heads α root f) where
  ofAxis i := ⟨group α root f i,e.fixed d _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : group α root f i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,g,h⟩ := e.other d i
    exact ⟨⟨k,fun a => h (a.symm.trans g)⟩,Subtype.ext g⟩
  direction _ := rfl

end Bound.Decorated

end NR53.Branched.Rescan.Period
