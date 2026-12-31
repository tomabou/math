import NR53.ReserveAdjust
import NR53.Constellation

/-! The list supplied to union consists exactly of the candidate and the earlier posted contacts. Its entries are valid axis names, never the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}

def neighbors (p : Pane F) (q : Index) (u : Stick F) (i : ℕ) :=
  pushId (i+1) (ask p q u i).2

theorem neighbor_length : (neighbors p q u i).1 ≤ degree q (i+1)+1 :=
  Nat.succ_le_succ ask_length

namespace Current
variable (c : Current R p L σ) (v : denotes u z) (w : Covers D q L a z)
include c v w

theorem positive_name (h : D.c ⬝ᵥ z = 0) (m : occurs (neighbors p q u a.val) j) :
    ∃ b : Fin n, j = b.val+1 := by
  rcases occurs_push.mp m with m|m
  · obtain rfl|⟨i,_,e⟩ := c.stamp_inv (ask_hits.mp m).2.1
    · exact ((c.from_base v w).mp m ((dotProduct_comm ..).trans h)).elim
    · exact ⟨i,e⟩
  · exact ⟨a,m.symm⟩

theorem contacts (h : ¬L.used a) :
    occurs (neighbors p q u a.val) (b.val+1) ↔
      b = a ∨ (L.add a z).sees D a b := by
  rw [neighbors,occurs_push,c.from_used v w]
  by_cases e : b = a
  · subst b; simp
  have m := L.same (j:=b) (x:=z) h
  rw [or_iff_right e,or_iff_left (by omega : a.val+1 ≠ b.val+1)]
  constructor
  · rintro ⟨l,t⟩
    refine ⟨Or.inr l,?_⟩
    rw [m l,Posted.fresh,D.form.skew]
    exact neg_ne_zero.mpr t
  · rintro ⟨l,t⟩
    have k : L.used b := Or.resolve_left l e
    rw [m k,Posted.fresh,D.form.skew] at t
    exact ⟨k,neg_ne_zero.mp t⟩

end Current

end

/-! Recover precisely the parts to be contracted from the physical list. The definition permits repeated contacts. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}

structure Mates (D : Family F (Fin n) U) (G : Posted F (Fin n)) (a : Fin n) (d : Ids) :
    Prop where
  sound : ∀ j, occurs d j → ∃ b : Fin n, j = b.val+1
  contacts : ∀ b, occurs d (b.val+1) ↔ b = a ∨ G.sees D a b

theorem Current.mates (c : Current R p L σ) (v : denotes u z) (w : Covers D q L a z)
    (e : D.c ⬝ᵥ z = 0) (h : ¬L.used a) :
    Mates D (L.add a z) a (neighbors p q u a.val) :=
  ⟨fun _ => c.positive_name v w e,fun _ => c.contacts v w h⟩

def hubs (x : Data F) (d : Ids) : Ids :=
  (d.1,tab 0 d.1 (fun i => x.2.1 (d.2 i - 1)))

namespace Mates
variable (m₀ : Mates D L a d)
include m₀

theorem here : occurs d (a.val+1) := (m₀.contacts _).mpr (Or.inl rfl)

theorem numbered : ∃ s : Fin d.1 → Fin n, ∀ i, d.2 i.val = (s i).val+1 := by
  choose s e using fun i : Fin d.1 => m₀.sound (d.2 i.val) ⟨_,i.isLt,rfl⟩
  exact ⟨s,e⟩

theorem test : Hubs.hit M (R.collect M L a) g₀ ↔
    ∃ b : Fin n, occurs d (b.val+1) ∧ (M g₀).pin = R.label M b := by
  constructor
  · rintro (h|⟨b,e,h⟩)
    · exact ⟨a,m₀.here,h⟩
    · exact ⟨b,(m₀.contacts _).mpr (.inr e),h⟩
  rintro ⟨b,h,v⟩
  rcases (m₀.contacts _).mp h with rfl|u
  · exact Or.inl v
  · exact Or.inr ⟨b,u,v⟩

end Mates

end

end NR53.Reserve
