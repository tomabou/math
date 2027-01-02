import NR15.Back.Diff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}

open Measure (reverse split row cut coeff trim secondVal)

variable (e : Step g s₀ i j a ref₀ k test₀)
include e

theorem lowCut : g.lo ≤ cut test₀ := by
  rw [e.eq,Front.trial,Measure.cut_eq,e.given.level]
  exact le_max_left .. 

theorem hot (n : coeff test₀ ≠ 0) : g.lo ≤ j ∧ g.lo ≤ i := by
  have t := e.given.ready
  rw [e.eq] at n
  have z := (t.same (t.main.1.mp n)).2.1
  obtain ⟨w,y⟩ := t.bmax.1 z
  have a := (mem_pane.mp w).2.1.trans_lt
    ((Book.small e.little.mem).index (mem_pane.mp w).1 y)
  exact ⟨a.le,a.le.trans e.lt.le⟩

theorem peak (u : reverse test₀ = true) :
    Present g.zone (trim test₀ a) := by
  let z := Measure.turn sens (Front.testData s₀ i j ref₀ k)
  have t : 0 < Measure.found z := by
    rw [e.eq,Front.trial,Measure.run,Measure.select] at u
    split at u
    · exact False.elim (Bool.false_ne_true u)
    exact (Nat.zero_le _).trans_lt (of_decide_eq_true
      (p:=Measure.top z < Measure.found z) u)
  obtain ⟨l,h⟩ := e.given.ready.peak.1 t
  refine ⟨_,l,?_⟩
  rw [trim,e.eq,Front.trial,Measure.cut_eq];exact h

theorem early (u : reverse test₀ = true) (v : Measure.split test₀ = false) :
    Short R (g.val j) g.lo := by
  have q := e.test
  rwa [Measure.Decision,ite_eq_left u,RankTest,ite_eq_right (by simp [v])] at q

theorem late (u : reverse test₀ = false) (v : Measure.split test₀ = false) :
    Short R (secondVal test₀ a (g.val j)) g.lo := by
  have q := e.test
  rwa [Measure.Decision,ite_eq_right (by simp [u]),RankTest,ite_eq_right (by simp [v])] at q

theorem diff (h : ClearFilm g f₀ i a) (c : Seen R g.hue rows)
    (v : coeff test₀ ≠ 0 → Warm g j x₁) :
    ClearFilm g (delta ((rows,g.hi),short f₀ (cut test₀),col x₁,coeff test₀)) i
      (secondVal test₀ a (g.val j)) := by
  refine delta_spec (h.short (lowCut e)) (e.colored.trim _) (g.mono _ e.little.mem)
    c (fun n => ⟨e.common n,(hot e n).2,(v n).2.2.2 (hot e n).1⟩) ?_
  exact (e.top.cap _).sub (g.below _ e.little.mem) _

theorem touch (u : Measure.split test₀ = true) : g.lo ≤ j := by
  cases y : reverse test₀ with
  | false =>
    have d : Front.Direct g s₀ i j a ref₀ k test₀ := ⟨e,u,y⟩
    exact d.cut.2.trans d.lt_j.le
  | true =>
    rw [e.eq,Front.trial,Measure.run,Measure.select] at u y
    split at u
    next h =>
      rw [ite_eq_left h] at y
      exact False.elim (Bool.false_ne_true y)
    have t := e.given.ready
    have l := t.bmax
    have r : 0 < Measure.top (Measure.turn sens (Front.testData s₀ i j ref₀ k)) :=
      Nat.pos_of_ne_zero fun v => by
        simp [Measure.split,Measure.small,v] at u
    obtain ⟨x,p⟩ := l.1 r
    exact (mem_pane.mp x).2.1.trans
      ((Book.small e.little.mem).index (mem_pane.mp x).1 p).le

end Back
end NR15.WP
