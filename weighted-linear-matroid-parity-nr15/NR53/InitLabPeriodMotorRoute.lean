import NR53.InitLabPeriodMotorBands

/-! Start the next common stage or certify that control returns to another rule. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}

theorem AtArrival.accept (r : AtArrival s b X) (y : b.2.2.1 = false)
    (fee : chargesAt s p = markedCost c Y.marks) (a : Header (s.next b) Y)
    (v : Y.live = X.live) (g : Y.Ready A c) (full : Completed A K ∅) (z : 0 < u)
    (q : s.permit b u = true) :
    u^5 ≤ Y.live.card ∧ ∃ H f k, WidthFrame (s.next b) A c Y H f k := by
  obtain ⟨l,m⟩ := (r.permit_regular y).mp q
  rw [← v] at l
  obtain ⟨d,t⟩ := r.fresh y
  exact ⟨l,a.launch ((next_charges s b p).trans fee) g full
    ((pow_pos z _).trans_le l) d t m⟩

theorem AtArrival.reject (r : AtArrival s b X)
    (a : Header (s.next b) Y) (v : Y.live = X.live)
    (g : Y.Ready A c) (full : Completed A K ∅) (z : 0 < u)
    (q : s.permit b u = false) :
    b.2.2.1 = false ∧ (Y.live.card < u^5 ∨
      ∃ G : Locations d h (sitesAt (s.next b) h),
        ForSet d (dataAt (s.next b) h) Y.live G ∧ (G.nodes Y.live).special Y.live.card) := by
  rw [← Bool.not_eq_true,r.permit,← v] at q
  refine ⟨Bool.eq_false_iff.mpr (fun e => q (Or.inl e)),?_⟩
  rcases lt_or_ge Y.live.card (u^5) with l|l
  · exact Or.inl l
  right
  apply a.special_exit g full ((pow_pos z _).trans_le l)
  cases t : separate (s.next b).1
  · exact (q (Or.inr ⟨l,t⟩)).elim
  rfl

end

/-! A logical position is either a pending retry or the remaining part of one selected common move. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}

def path (s : State) (d h i : ℕ) := dualAt s d h (s.elapsed+i)
def number (s : State) (Y : Snapshot d p h) (i : ℕ) :=
  {Y with dual := path s d h i}

def chosenSites (s : State) (d : ℕ) := Substitute.Pool.chosen d (decides s.1)

inductive Course (A : Mat F d p) (c : Fin p → ℤ) (s : State) :
    Snapshot d p h → ℕ → Prop where
  | retry {X : Snapshot d p h} (a : Waiting s X) : Course A c s X 0
  | width {X : Snapshot d p h} {G : Locations d h (sitesAt s h)}
      {f : Fin (sitesAt s h) → ℕ} {k : Fin (sitesAt s h)} (J : Selection p)
      (r : WidthFrame s A c X G f k) :
      Course A c s (Stock.Meter.point G X J s.elapsed) (f k - s.elapsed)

structure Position (A : Mat F d p) (c : Fin p → ℤ) (u : ℕ)
    (s : State) (Y : Snapshot d p h) (w : ℕ) : Prop where
  prepared : Y.Prepared A c
  fees : chargesAt s p = markedCost c Y.marks
  positive : 0 < Y.live.card
  small : Y.live.card ≤ u^8
  large : s.moving = true → u^5 ≤ Y.live.card
  course : Course A c s Y w

theorem Course.dimensions (r : Course A c s Y w) :
    s.rows = d ∧ s.pairs = p ∧ s.tree.1 = h := by
  cases r with
  | retry p => exact ⟨p.rows,p.pairs,p.edges⟩
  | width _ p => exact ⟨p.rows,p.pairs,p.edges⟩

theorem Course.mode (r : Course A c s Y w) :
    (s.moving = true ↔ 0 < w) ∧ (s.moving = false ↔ w = 0) := by
  cases r with
  | retry p => simp [p.retry]
  | width _ p =>
    have := p.before
    simp only [p.moving]
    simp
    omega

/-! The numerical path starts at the saved prices and keeps the selected markers fixed. -/
theorem WidthFrame.number (r : WidthFrame s A c X G f k) (J : Selection p)
    (v : i ≤ f k - s.elapsed) :
    Motor.number s (Stock.Meter.point G X J s.elapsed) i =
      Stock.Meter.point G X J (s.elapsed+i) := by
  have t : s.elapsed+i ≤ f k := by have := r.before; omega
  rw [Motor.number,path,r.holds t J]
  rfl

theorem Course.start (r : Course A c s Y w) :
    path s d h 0 = Y.dual := by
  cases r with
  | retry a => rw [path,a.reset,Nat.zero_add,a.toHeader.initial]
  | width J a =>
    rw [path,Nat.add_zero]
    exact a.holds a.before.le J

theorem Course.zero (r : Course A c s Y w) : number s Y 0 = Y := by
  rw [number,r.start]

theorem Course.assignment (r : Course A c s Y w) (j : Fin d) :
    s.feesAt j.val = if j ∈ chosenSites s d then 0 else 1 := by
  rw [State.feesAt,r.dimensions.1,idle_val _ j,chosenSites]
  simp only [Substitute.Pool.chosen_iff]

theorem Course.bound (r : Course A c s Y w) : w ≤ s.cutoff := by
  cases r with
  | retry _ => exact Nat.zero_le _
  | width _ z => exact z.bound

theorem Course.reset (r : Course A c s Y w) (h : w = 0) : s.cutoff = 0 := by
  have x := r.mode.2.mpr h
  simp [State.cutoff,x]

end

end Motor
end Bound

end NR53.Branched.Rescan.Period
