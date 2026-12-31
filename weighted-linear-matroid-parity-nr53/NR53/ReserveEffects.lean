import NR53.ReserveOffice
import NR53.DelayedGood

/-! Each physical operation realizes a legal move. In particular, the name retained on a tie is the one found by the program. -/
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
namespace Implements
variable (m₀ : Implements R z₀ k v)
include m₀

theorem card_eq (a : Fin n) :
    card z₀ k a.val = title (v.M (R.ofAxis a)) := m₀.links.get m₀.writes.data _

theorem wake (g : Delayed.Frame E v.M v.L v.order)
    (d : ¬(v.M (R.ofAxis a)).live) (f : First D v.L v.order a t y) :
    Implements R (activate z₀ a.val t) k (v.wakeAt R a t y) :=
  ⟨m₀.writes,m₀.links.activate m₀.writes.data g d f⟩

theorem climbs (g : Delayed.Frame E v.M v.L v.order)
    (p : R.permits v.M a) (s : Pressure D R v.M v.L v.order a) :
    ∃ b, v.L.used b ∧ v.order b = (v.M (R.ofAxis a)).time ∧
      Implements R (climb z₀ k a.val) k (v.pullAt R a b) := by
  obtain ⟨b,u,e,_⟩ := g.can_rise p s
  have key : boss z₀ k a.val = b.val+1 := by
    rw [boss,m₀.card_eq]
    change z₀.1.2.1 (v.M (R.ofAxis a)).time = _
    rw [← e,m₀.writes.back _ u]
  rw [climb,key,Nat.add_sub_cancel]
  exact ⟨b,u,e,m₀.writes,m₀.links.pull_ok m₀.writes.data g.toSheet (g.permits _ u).1 a⟩

theorem adds (g : Delayed.Frame E v.M v.L v.order)
    (p : R.permits v.M a) (s : ¬Pressure D R v.M v.L v.order a)
    (h : ¬v.L.used a) (f : Fresh v.L v.order v.next)
    (b : Covers D q v.L a (R.ray v.M a)) :
    ∃ l, R.Keeps v.M (v.L.add a (R.ray v.M a)) a l ∧
      Implements R (commit z₀ q k a.val) k (v.addAt R a l) := by
  have e := m₀.writes.parent_key g p
  obtain ⟨l,u,r⟩ := m₀.links.adjusted m₀.writes.toCurrent g p s h f e b
  have w := m₀.writes.append (a:=a) rfl (m₀.writes.corrected g p e) h f
  simp only [commit,corrected,boss,m₀.card_eq]
  exact ⟨l,u,w,r⟩

end Implements

end NR53.Reserve
