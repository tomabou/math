import FastLDMI.Wave.Form

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
namespace Turn
variable (e : Turn C A p k s x b y J ψ P v)
include e


theorem fail (m : On C A k ρ s.left s.rep) (u : P.Silent (next k ρ c)) :
    Refuted (symbols (put C k x)) (next k ρ c) univ (p,k) := by
  obtain ⟨g,f⟩ := inflate e.dock e.new m c
  intro t n j
  exact ((e.probe.report g f).fail u).2.2 t (j.live g.upper f n) j

theorem read (m : On C A k ρ s.left s.rep) {a : Label I K} {w : Finset I}
    (u : Leading (next k ρ c) a (P.deck [] (p,k)))
    (q : Replay (symbols (put C k x)) a.2.stack ∅ 0 w n) :
    let D := view (symbols (put C k x)) (next k ρ c)
    Opt D univ (D p) (D k) w ∧ n ≤ w.card := by
  obtain ⟨g,f⟩ := inflate e.dock e.new m c
  obtain ⟨_,_,a,b⟩ := Script.read u q
  cases b
  exact (e.probe.report g f).best.restore g.upper f _ _ a

theorem ordered : Ordered (view (symbols (put C k x)) (0 : I → K)) :=
  e.zero.1.upper

theorem regular (m : y = true) (r : stable A s (result k J ψ v)) (h : Fits A s ρ) :
    QuietList (next k ρ c) v.keep ↔ c = scale b k v * ρ (s.rep p) := by
  obtain ⟨u,j⟩ := e.one r m
  have a := e.form m j h c
  have g := e.base m j
  rw [e.unchanged r e.dock.hub] at a
  simp [j,QuietList,a,mul_eq_zero,g,sub_eq_zero]

theorem jump (m : y = true) (r : stable A s (result k J ψ v))
    (h : Fits A s ρ) (c₁ : c = scale b k v * ρ (s.rep p)) :
    QuietList (next k ρ c) v.keep ∧
      v.ratio (s.rep p) * ρ (s.rep p) = ρ (s.rep p) := by
  have z := (e.regular m r h).mpr c₁
  have a := e.ratio h (by simp [Good,m]) z e.dock.hub
  rw [e.unchanged r e.dock.hub] at a
  exact ⟨z,a.symm⟩


end Turn
end
end FastLDMI.Wave
