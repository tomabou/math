import NR53.NeedleSkip
import NR53.UncutBoardStep

/-! An ordered index is a specification for a stream, not an instruction for computing the order or a zero-cost sorting primitive. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s r t j i k : ℕ}

def pointAt (L : Finset ℕ) (t j : ℕ) :=
  if h : j < L.card then (L.orderIsoOfFin rfl ⟨j,h⟩).val else t

theorem point_mem (t : ℕ) (b : j < L.card) : pointAt L t j ∈ L := by
  rw [pointAt,dite_eq_left b]
  exact (L.orderIsoOfFin rfl ⟨j,b⟩).property

theorem point_strict (t : ℕ) (u : i < j) (v : j < L.card) :
    pointAt L t i < pointAt L t j := by
  rw [pointAt,dite_eq_left (u.trans v),pointAt,dite_eq_left v]
  exact (L.orderIsoOfFin rfl).strictMono (a:=⟨i,u.trans v⟩) (b:=⟨j,v⟩) u

theorem point_present (t : ℕ) (h : i ∈ L) : ∃ j < L.card, pointAt L t j = i := by
  obtain ⟨j,e⟩ := (L.orderIsoOfFin rfl).surjective ⟨i,h⟩
  refine ⟨j.val,j.isLt,?_⟩
  rw [pointAt,dite_eq_left j.isLt]
  exact congrArg Subtype.val e

theorem point_image (L : Finset ℕ) (t : ℕ) :
    (range L.card).image (pointAt L t) = L := by
  ext i
  simp only [mem_image,mem_range]
  exact ⟨fun ⟨j,h,e⟩ => e ▸ point_mem t h, point_present t⟩

theorem point_sum (L : Finset ℕ) (t : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range L.card, f (pointAt L t j) = ∑ i ∈ L, f i := by
  have h : Set.InjOn (pointAt L t) (range L.card) := by
    intro i u j v e
    rcases lt_trichotomy i j with b|b|b
    · exact ((point_strict t b (mem_range.mp v)).ne e).elim
    · exact b
    exact ((point_strict t b (mem_range.mp u)).ne e.symm).elim
  exact (sum_image h (f:=f)).symm.trans (congrArg (fun S : Finset ℕ => ∑ i ∈ S, f i)
    (point_image L t))

@[simp] theorem point_last (L : Finset ℕ) (t : ℕ) : pointAt L t L.card = t :=
  dite_eq_right (lt_irrefl _)

/-! A selected segment may contain additional harmless instructions, but may only omit instructions proved to leave the desk unchanged. -/
section
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online.Sweep

structure Covers (a : Track F) (s t : ℕ) (L : Finset ℕ) : Prop where
  lo : s ≤ t
  hi : t ≤ a.pos a.stops
  subset : L ⊆ Ico s t
  keep : ∀ i, s ≤ i → i < t → i ∈ a.required → i ∈ L

namespace Covers
variable (p : Covers a s t L)
include p

theorem at_index (h : j < L.card) : s ≤ pointAt L t j ∧ pointAt L t j < t :=
  mem_Ico.mp (p.subset (point_mem t h))

theorem window (j : ℕ) : s ≤ pointAt L t j ∧ pointAt L t j ≤ t := by
  by_cases h : j < L.card
  · exact ⟨(p.at_index h).1,(p.at_index h).2.le⟩
  rw [pointAt,dite_eq_right h]
  exact ⟨p.lo,le_rfl⟩

theorem vacant (h : s ≤ i) (b : i ≤ k) (c : k ≤ t)
    (z : ∀ r ∈ L, i ≤ r → k ≤ r) : a.desk i = a.desk k := by
  induction k,b using Nat.le_induction with
  | base => rfl
  | succ k b ih =>
    have q : k ∉ a.required :=
      fun r => (Nat.lt_succ_self k).not_ge (z _ (p.keep k (h.trans b) c r) b)
    exact (ih (Nat.le_of_succ_le c) fun r e l => Nat.le_of_succ_le (z r e l)).trans
      (skip_desk a (lt_of_lt_of_le c p.hi) q).symm

theorem before_first : a.desk s = a.desk (pointAt L t 0) := by
  refine p.vacant le_rfl (p.window 0).1 (p.window 0).2 ?_
  intro r b _
  obtain ⟨j,u,rfl⟩ := point_present t b
  rcases Nat.eq_zero_or_pos j with e|e
  · rw [e]
  exact (point_strict t e u).le

theorem between (b : j < L.card) :
    a.desk (pointAt L t j+1) = a.desk (pointAt L t (j+1)) := by
  have l : pointAt L t j < pointAt L t (j+1) := by
    by_cases e : j+1 < L.card
    · exact point_strict t (Nat.lt_succ_self _) e
    rw [show j+1=L.card by omega,point_last]
    exact (p.at_index b).2
  refine p.vacant ((p.at_index b).1.trans (Nat.le_succ _)) l (p.window _).2 ?_
  intro r y h
  obtain ⟨k,u,rfl⟩ := point_present t y
  have w : j < k := by
    rcases lt_trichotomy j k with e|e|e
    · exact e
    · subst k;omega
    have := point_strict t e b
    omega
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ k from w) with e|e
  · rw [e]
  exact (point_strict t e u).le

end Covers

end

end NR53.Phys.Uncut.Timeline.Track
