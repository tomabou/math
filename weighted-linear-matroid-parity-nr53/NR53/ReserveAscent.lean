import NR53.ReserveEffects
import NR53.DelayedClose
import NR53.GuardTrace

/-! During an uninterrupted ascent the posted book never changes. Cache the raw answer once, then follow earlier parents as long as necessary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}

section

abbrev Climber (F : Type) := Office F × ℕ × ℕ × Reply
def check (w : Climber F) := press w.2.2.2 (card w.1 w.2.1 w.2.2.1).2.1
def liftOne (w : Climber F) : Climber F := (climb w.1 w.2.1 w.2.2.1,w.2)
def launch (z : Office F) (q : Index) (k i : ℕ) : Climber F :=
  (z,k,i,raw z.1.1 q i)
def Ascent (q : Index) (k i : ℕ) (z w : Office F) (t : ℕ) :=
  Guard.Trace check liftOne (launch z q k i) t (launch w q k i)

namespace Implements
variable (m₀ : Implements R z₀ k v)
include m₀

theorem check_ok (b : Covers D q v.L a (axis F a)) :
    check (launch z₀ q k a.val) = true ↔ Pressure D R v.M v.L v.order a := by
  simp only [check,launch,m₀.card_eq]
  exact m₀.writes.pressure b

omit m₀ in
theorem ascend {v : Desk F H (Fin n)} {z₀ : Office F} (m₀ : Implements R z₀ k v)
    (g : Delayed.Good E A P v) (h : a ∈ A) (p : R.permits v.M a)
    (c : ¬v.L.used a) (b : Covers D q v.L a (axis F a)) :
    ∃ w z t, Delayed.Chain R A P v w t ∧ Ascent q k a.val z₀ z t ∧
      Implements R z k w ∧ w.L = v.L ∧ R.permits w.M a ∧
      ¬w.L.used a ∧ ¬Pressure D R w.M w.L w.order a ∧
      (∀ k, (w.M k).live ↔ (v.M k).live) := by
  by_cases e : Pressure D R v.M v.L v.order a
  · obtain ⟨j,u,d,r⟩ := m₀.climbs g.frame p e
    have y : Move R A P v (v.pullAt R a j) := .rise h p c e u d
    obtain ⟨w,z,t,l,m,s,f,i,o,x,u₀⟩ := ascend r (g.follow y) h (g.permits y _ p) c b
    refine ⟨w,z,t+1,?_,.more ((m₀.check_ok b).mpr e) m,s,f,i,o,x,
      fun k => (u₀ k).trans ((g.frame.pull_fuse p e u d).live k)⟩
    rw [Nat.add_comm]
    exact (Delayed.Chain.step .nil y).trans l
  exact ⟨v,z₀,0,.nil,.halt (Bool.eq_false_iff.mpr (mt (m₀.check_ok b).mp e)),
    m₀,rfl,p,c,e,fun _ => Iff.rfl⟩
termination_by due R v
decreasing_by exact g.drop y

end Implements

end

/-! One candidate consists of an uninterrupted sequence of parent moves followed by its unique publication. The public cap is three times the number of axes. -/
def capacity (z : Office F) := 3*z.1.1.1.1.1

structure DoneAt (q : Index) (k i : ℕ) (z y : Office F) (t : ℕ) : Prop where
  process : ∃ w, Ascent q k i z w t ∧ y = commit w q k i
  bound : t ≤ capacity z

def feeAt (q : Index) (k i t : ℕ) := (degree q (i+1)+t+2)*(k+1)

theorem Implements.limit (m₀ : Implements R z₀ k v)
    (g : Delayed.Good E A P v) (d : Delayed.Chain R A P v w t) :
    t ≤ capacity z₀ := by
  rw [capacity,m₀.writes.data.length]
  simpa using d.total g

end NR53.Reserve
