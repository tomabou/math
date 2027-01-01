import FastLDMI.Global.Grid.Begin

/-! # Filling one column by local edge arithmetic -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

def fillRow (S : Initial T W I K) (e u v : W) (D : MatrixD (Axes T I) W) (i : Axes T I) := do
  let a ← Pulse.read D i
  let d ← Pulse.read a u
  let q ← atSite S i
  let j ← separates S.tree e q v
  let l ← doubleLength S.tree e
  let c ← test j (fun _ => plus d l) (fun _ => minus d l)
  put a v c

theorem fillRow_le (S : Initial T W I K) (e u v : W) (D : MatrixD (Axes T I) W)
    (i : Axes T I) : (fillRow S e u v D i).time ≤ 54 := by
  have b := atSite_time S i
  simp only [fillRow,separates,doubleLength,bind_time,bind_val,Pulse.read,plus,minus,put,
    test_time,Pulse.xor]
  split <;> omega

theorem fillRow_eq (g : S.tree.Link e u v)
    (i : Axes T I) (j : D i u = Mount.distances S i u) :
    (fillRow S e u v D i).val = Function.update (D i) v (Mount.distances S i v) := by
  have l : (twice S.tree).Link e u v := ⟨twice_shape g.shape,g.edge,g.ends⟩
  simp only [fillRow,bind_val,Pulse.read,put,atSite_val,separates_val,test_val,
    doubleLength_val,plus,minus,j]
  exact congrArg (Function.update (D i) v) (extend_metric l (S.tree.place S.site i)).symm

def fill (b : Axis (Axes T I)) (S : Initial T W I K) (e u v : W) (x : State T I W) := do
  let s ← Pulse.fst x
  let D ← Pulse.snd x
  let s' ← put s v true
  let D' ← tab b (fillRow S e u v D)
  Pulse.join s' D'

theorem fill_le (b : Axis (Axes T I)) (S : Initial T W I K) (e u v : W) (x : State T I W) :
    (fill b S e u v x).time ≤ 20+b.len*58 := by
  have h := tab_le b (fillRow_le S e u v x.2)
  simp only [fill,bind_time,bind_val,Pulse.fst,Pulse.snd,put,Pulse.join]
  omega

variable {x : State T I W}

structure Progress (S : Initial T W I K) (r : W) (x y : State T I W) : Prop where
  reached : Reached S r y
  bound : (missing S.tree y.1).card ≤ (missing S.tree x.1).card - 1

theorem fill_ok (b : Axis (Axes T I)) (g : S.tree.Link e u v)
    (h : Reached S r x) (p : x.1 u = true) (q : x.1 v = false) :
    Progress S r x (fill b S e u v x).val := by
  have t : (fill b S e u v x).val.1 = Function.update x.1 v true := rfl
  constructor
  · constructor
    · rw [t]
      simp only [Function.update_apply,h.root,ite_self]
    intro i w m
    have a : (fill b S e u v x).val.2 i = Function.update (x.2 i) v (Mount.distances S i v) :=
      fillRow_eq g i (h.exact i u p)
    rw [a]
    by_cases z : w = v
    · rw [z,Function.update_self]
    rw [Function.update_of_ne z]
    rw [t,Function.update_of_ne z] at m
    exact h.exact i w m
  have s : missing S.tree (fill b S e u v x).val.1 = (missing S.tree x.1).erase v := by
    rw [t]
    ext j
    by_cases a : j = v
    · simp [a,missing]
    simp [missing,a,Function.update_of_ne a]
  rw [s,card_erase_of_mem (show v ∈ missing S.tree x.1 from mem_filter.mpr ⟨g.rev.first,q⟩)]

end
end FastLDMI.Global.Spans
