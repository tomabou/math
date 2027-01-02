import NR15.Flag.OrderedIndexed
import NR15.Flag.RosterPay

/-! The numerical heavy-arm list in the solver log is complete,
ordered, and carries all transition coefficients of a braid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}


structure Linked (z : Roster.Sheet F) (e : I → ℕ) (H : Finset I)
    (w : Sequence I F) (tip : J → I) (ord key : J → ℕ)
    (pos : J → Fin w.length) : Prop where
  set : ∀ v, tip v ∈ H
  inside : ∀ v, key v < z.1.1
  pack : ∀ i < z.1.1, ∃ v, key v = i
  single : Function.Injective key
  sorted : ∀ v w, ord v < ord w ↔ key v < key w
  names : ∀ v, z.1.2 (key v) = e (tip v)
  first : ∀ v, Primary w (tip v) (pos v)
  rise : ∀ v u, ord v < ord u → pos v < pos u

namespace Linked
variable (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}

include l g in
theorem point (v : J) : (pos v).val = Wires.unit z.2.1 (e (tip v)) :=
  congrArg Fin.val ((l.first v).unique (g.primary (tip v) (l.set v)))

variable [Nonempty J]

def item (i : ℕ) : J := if m : i < (live z).1 then
  Classical.choose (l.pack _ (Roster.valid m).1) else Classical.choice ‹Nonempty J›

theorem position (u : i < (live z).1) : key (l.item i) = (live z).2 i := by
  rw [item,dite_eq_left u]
  exact Classical.choose_spec (l.pack _ (Roster.valid u).1)

theorem identify (u : i < (live z).1) : name (view z) i = e (tip (l.item i)) := by
  rw [← l.names,l.position u]; rfl

theorem present (u : i < (live z).1) :
    Wires.active z.2.1 (e (tip (l.item i))) := by
  rw [← l.identify u]
  exact (Roster.valid u).2

theorem covered (m : Wires.active z.2.1 (e (tip v))) :
    ∃ i < (live z).1, l.item i = v := by
  rw [← l.names] at m
  obtain ⟨i,u,r⟩ := Roster.every (l.inside v) m
  exact ⟨i,u,l.single ((l.position u).trans r)⟩

theorem rises (d : i < j) (u : j < (live z).1) :
    ord (l.item i) < ord (l.item j) := by
  rw [l.sorted,l.position (d.trans u),l.position u]
  exact Roster.increasing d u

theorem next (u : i+1 < (live z).1) : change (view z) i =
    Wires.jump z.2.2 (e (tip (l.item i))) (e (tip (l.item (i+1)))) := by
  rw [at_change (show i < (view z).2.1 from Nat.lt_of_succ_lt u),
    l.identify (Nat.lt_of_succ_lt u),l.identify u]
  rfl

include g in
theorem earlier (u : i+1 < (live z).1) :
    Wires.unit z.2.1 (e (tip (l.item i))) <
      Wires.unit z.2.1 (e (tip (l.item (i+1)))) := by
  rw [← l.point g,← l.point g]
  exact l.rise _ _ (l.rises (Nat.lt_succ_self _) u)

def braid : Braid w tip ord pos where
  n := (live z).1
  item := l.item
  q i := q (tip (l.item i))
  coeff i := Wires.factor z.2.1 (e (tip (l.item i)))
  jump := change (view z)
  present _ u := by
    rw [(l.first _).unique (g.primary _ (l.set _))]
    exact g.present (l.set _) (l.present u)
  clear _ u _ _ := g.other _ (l.set _) (l.present u) _ (l.set _)
  ordered _ _ d u := l.rises d u
  early _ u := l.rise _ _ (l.rises (Nat.lt_succ_self _) u)
  ratio i u _ := by
    rw [l.next u,(l.first _).unique (g.primary _ (l.set _))]
    exact g.ratio _ (l.set _) _ (l.set _) (l.present (Nat.lt_of_succ_lt u)) (l.present u)
      (l.earlier g u)
  reset i u c := by
    rw [l.next u] at c
    rw [(l.first _).unique (g.primary _ (l.set _))]
    exact g.change (l.set _) (l.set _) (l.present (Nat.lt_of_succ_lt u)) (l.present u)
      (l.earlier g u) c

end Linked
end NR15.Flag.Ordered.TF
