import FastLDMI.Audit.Dual.Reserve

/-!
# Preservation at fixed prices

A batch may perform multiple pivots. Its final price bound holds even
when the last pivot consumes all remaining terminals.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric

variable {T I K V : Type} {l : Limits} {B C : Tree T V} {x y : Face T I K}

theorem Safe.align (p : Safe l (x.snap B)) (e : B.Equivalent C x.chart.live) :
    Safe l (x.snap C) :=
  p.copy rfl rfl e.lengths.symm

theorem Safe.reset (p : Safe l (x.snap B)) : Safe l (x.reset.snap B) :=
  p.copy rfl rfl rfl

variable [DecidableEq I]

theorem Safe.watch (p : Safe l (x.snap B)) (u : Finset I) :
    Safe l ((x.watch u).snap B) :=
  p.copy rfl rfl rfl

variable [DecidableEq T]

omit [DecidableEq I] in
theorem Safe.zero (p : Safe l (x.snap B)) {u : Finset T}
    (hy : y.chart.live = x.chart.live \ u)
    (e : ∀ i, y.chart.price i = if i ∈ u then 0 else x.chart.price i) :
    Safe l (y.snap B) := by
  have v := p.upper
  have a := p.lower
  have c := p.length
  have g := p.spread
  simp only [Face.snap] at a c g v
  refine ⟨⟨?_,c,?_⟩,?_⟩ <;> simp only [Face.snap]
  · intro i; rw [e i]
    split
    · omega
    · exact a i
  · intro i j hj
    obtain ⟨hj,ne⟩ := mem_sdiff.mp (hy ▸ hj : j ∈ x.chart.live \ u)
    rw [e j,if_neg ne,e i]
    split
    · have := a j
      omega
    · exact g i j hj
  · intro i; rw [e i]
    split
    · have := l.top_ge
      omega
    · exact v i

theorem Safe.pivot (p : Safe l (x.snap B)) (M : Mat (Axes T I) K)
    (u : Finset T) (d : Finset I) : Safe l ((x.pivot M u d).snap B) :=
  p.zero (u:=u) rfl (fun _ => rfl)

variable [Fintype T] [Fintype I] [Field K]

theorem Safe.marked {D : Data T I} {c : Cap} {r : Report} (p : Safe l (x.snap B))
    (h : Face.Marked D x c y r) : Safe l (y.snap B) := by
  induction h with
  | finish | failed => exact p
  | @more x y c u d M g r _ _ _ _ _ _ _ ih =>
    exact ih (p.zero (u:=u) rfl (fun _ => rfl))

theorem Safe.maximum (p : Safe l (x.snap B)) (h : x.Maximum y) :
    Safe l (y.snap B) := by
  obtain ⟨M,u,d,_,_,rfl⟩ := h
  exact p.pivot M u d

theorem Safe.consume {m : Bool} (p : Safe l (x.snap B)) (h : x.Consume m y) :
    Safe l (y.snap B) := by
  rcases h with ⟨_,rfl⟩|⟨M,u,d,s,_,_,_,_,rfl⟩
  · exact p
  · exact (p.pivot M u d).watch s

theorem Safe.open {m : Bool} (p : Safe l (x.snap B)) (h : x.Open m y) :
    Safe l (y.snap B) := by
  rcases h with rfl|⟨M,d,s,_,_,rfl⟩
  · exact p
  · exact (p.pivot M ∅ d).watch s

end FastLDMI.Audit.Dual
