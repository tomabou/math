import Rank2.UniformForest.InteriorFlight
import Rank2.UniformForest.Winning
import Rank2.Forest.JournalIndex
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Forest.GroupWrite Forest.Retry Forest.Secant UniformDense
open scoped Classical

namespace Beacon
variable {H : Type} [Fintype H] {D : Deck m H} {D₀ : Deck m Y.nodes}
    {x : A K} {h : K → ℕ}


noncomputable def seed (A : Wire) (D : Deck m H) (i : D.Keys) :
    Code A (Addr H) := .addr (D.owner i)

def allOn (A : Wire) (D : Deck m H) (_ : D.Keys) :
    Code A Flag := .flag true

theorem count_writes (l : List D.Keys) :
    l.length ≤ ((applyAll (seed A D) (allOn A D) l).run h x).work := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [applyAll,List.length_cons]
    simp only [Code.run, Run.bind]
    refine Nat.add_le_add ih ?_
    simp [GroupWrite.assign,allOn,Code.run,Run.bind,Run.pure,Run.step]

theorem exactTrace (h : K → ℕ) (x : A K) (D : Deck m H) :
    ∃ w, Trace h D.dispatch x w 0 (.send D.book x) ∧ D.extra.length ≤ w := by
  let P := applyAll (seed A D) (allOn A D) (List.finRange D.extra.length)
  have hp := appliedAt (r:=seed A D) (q:=allOn A D) (x:=x) (h₀:=h)
    (owner:=D.owner) (ok:=fun _ => True)
    (fun _ => ⟨rfl,(by decide : 1≤12),le_rfl⟩)
    (fun _ => ⟨rfl,(by decide : 1≤24),le_rfl⟩) (List.finRange D.extra.length)
  let v : Both A (Directory H) K := (x,GroupWrite.codes D.index)
  obtain ⟨a,h₁⟩ := Neutral.collect (f:=GroupWrite.lookup (A:=A) (J:=H) D.extra.length)
    (u:=D.index) (h:=h) (x:=v) (fun j => identified
      (Fintype.card_fin D.extra.length).le D.index j)
  have hs : Trace h (.send D.index (V:=fun _ => A) Code.fst) v 0 0
      (.send D.index x) := Trace.send (V:=fun _ => A) h v D.index Code.fst
  have hh := h₁.bind (q:=fun t => Flow.send (V:=fun _ => A) t .fst) hs
  have he : (Code.pair .arg P |>.run h x).val = v := by
    simp only [P,Code.run,Run.pure,Run.bind,hp.1]
    rfl
  change Trace h _ v _ _ _ at hh
  rw [←he] at hh
  have hr := Trace.after (a:=x) (Code.pair .arg P) hh
  have hi : Trace h (along (List.finRange D.extra.length) D.extra.length (seed A D)
      (allOn A D)) x ((P.run h x).work+a) 0 (.send D.index x) := by
    have hp' : (P.run h x).peak = 0 := Nat.eq_zero_of_le_zero hp.2.2
    simp only [Code.run,Run.pure,Run.bind,hp',Nat.max_zero,
      Nat.zero_add,Nat.add_zero] at hr
    exact hr
  refine ⟨(P.run h x).work+a,hi.bind (q:=fun t => if ht : D.Covers t then Flow.label (⟨t,ht⟩ : D.Lookup) else .fail)
    (w':=0) (b':=0) ?_,?_⟩
  · rw [dite_eq_left D.addressed]
    exact Trace.label h x D.book
  · have hu := count_writes (D:=D) (h:=h) (x:=x) (List.finRange D.extra.length)
    rw [List.length_finRange] at hu
    exact hu.trans (Nat.le_add_right ..)

end Beacon
end Rank2.UniformForest.Interior
