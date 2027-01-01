import FastLDMI.Global.Grid.Fill

/-! # A bounded loop over the tree capacity -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

variable {x : State T I W}

def choose (b : Axis (Axes T I)) (S : Initial T W I K) (x : State T I W) (e : W) := do
  let u ← Pulse.read S.tree.src e
  let v ← Pulse.read S.tree.dst e
  let f ← Pulse.fst x
  let s ← Pulse.read f u
  test s (fun _ => fill b S e u v x) (fun _ => fill b S e v u x)

theorem choose_le (b : Axis (Axes T I)) (S : Initial T W I K) (x : State T I W) (e : W) :
    (choose b S x e).time ≤ 37+b.len*58 := by
  simp only [choose,bind_time,bind_val,Pulse.fst,Pulse.read,test_time]
  split
  · have := fill_le b S e (S.tree.src e) (S.tree.dst e) x; omega
  · have := fill_le b S e (S.tree.dst e) (S.tree.src e) x; omega

theorem choose_ok (b : Axis (Axes T I)) (g : S.tree.Shape)
    (p : Reached S r x) (q : frontier S.tree x.1 e) :
    Progress S r x (choose b S x e).val := by
  simp only [choose,bind_val,Pulse.fst,Pulse.read,test_val]
  split
  · rename_i m
    exact fill_ok b ⟨g,q.1,.inl ⟨rfl,rfl⟩⟩ p m
      (Bool.eq_false_iff.mpr fun h => q.2 (m.trans h.symm))
  rename_i m
  have n := Bool.eq_false_iff.mpr m
  apply fill_ok b ⟨g,q.1,.inr ⟨rfl,rfl⟩⟩ p _ n
  by_contra! h
  exact q.2 (n.trans (Bool.eq_false_iff.mpr h).symm)

def grow (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K)
    (x : State T I W) (_ : W) := do
  let f ← Pulse.fst x
  let e ← first a S.tree f
  Pulse.cases e (fun _ => ref x) (choose b S x)

theorem grow_le (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K)
    (x : State T I W) (j : W) :
    (grow a b S x j).time ≤ 57+a.len*56+b.len*58 := by
  have c := first_le a S.tree x.1
  simp only [grow,bind_time,bind_val,Pulse.fst]
  cases h : (first a S.tree x.1).val with
  | none => simp only [Pulse.cases,ref_time]; omega
  | some e => simp only [Pulse.cases]; have := choose_le b S x e; omega

theorem grow_ok (a : Axis W) (b : Axis (Axes T I)) (g : S.tree.Shape)
    (h : r ∈ S.tree.verts) (p : Reached S r x) (j : W) :
    Progress S r x (grow a b S x j).val := by
  have q := first_spec a S.tree x.1
  simp only [grow,bind_val,Pulse.fst]
  cases c : (first a S.tree x.1).val with
  | some e =>
    rw [c] at q
    exact choose_ok b g p q
  | none =>
    rw [c] at q
    have d : missing S.tree x.1 = ∅ := by
      by_contra b
      obtain ⟨_,e⟩ := accessible g h p.root (nonempty_iff_ne_empty.mpr b)
      exact q _ e
    exact ⟨p,show (missing S.tree x.1).card ≤ _ from by simp [d]⟩

theorem all_ok (a : Axis W) (b : Axis (Axes T I)) (g : S.tree.Shape)
    (h : r ∈ S.tree.verts) (p : Reached S r x) (l : List W) :
    let y := (Pulse.walk (grow a b S) x l).val
    Reached S r y ∧ (missing S.tree y.1).card ≤ (missing S.tree x.1).card - l.length := by
  induction l generalizing x with
  | nil => exact ⟨p,le_rfl⟩
  | cons j l ih =>
    have e := grow_ok a b g h p j
    have t := ih e.reached
    exact ⟨t.1,t.2.trans (by have := e.bound; rw [List.length_cons]; omega)⟩

end
end FastLDMI.Global.Spans
