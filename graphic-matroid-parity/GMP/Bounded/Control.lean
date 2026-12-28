import GMP.Bounded.Blocks

/-!
# A change of sparse library through control flow

Each constructor propagates the result actually returned by its
subprogram. In particular the changed trace uses the same arm of
each branch and the same first stopping iteration.
-/

namespace GMP.Execution.Bounded.Sim

open Physical (Run only)

variable {X Y W : Type}

theorem pointwise {r : X → Run Y} {g : X → Log Y}
    (h : ∀ x, Sim (r x) (g x)) :
    ∃ f : X → List Event, r = (fun x => only ((g x).1,f x)) ∧
      ∀ x, Blocks (g x).2 (f x) := by
  unfold Sim at h
  choose f eq ok using h
  exact ⟨f,funext eq,ok⟩

theorem join_rule {r : Run X} {s : X → Run Y} {x : Log X} {g : X → Log Y}
    (a : Sim r x) (b : ∀ y, Sim (s y) (g y)) :
    Sim (Physical.join r s) (join x g) := by
  obtain ⟨e,rfl,h⟩ := a
  obtain ⟨f,rfl,k⟩ := pointwise b
  exact ⟨e ++ .assign :: f x.1,Physical.join_only _ (fun y => ((g y).1,f y)),
    h.append ((k x.1).cons _)⟩

theorem branch_rule {r : Run Bool} {t f : Run X} {b : Log Bool} {u v : Log X}
    (hb : Sim r b) (ht : Sim t u) (hf : Sim f v) :
    Sim (Physical.choose r t f) (choose b (fun _ => u) (fun _ => v)) := by
  obtain ⟨e,rfl,p⟩ := hb
  obtain ⟨a,rfl,q⟩ := ht
  obtain ⟨c,rfl,k⟩ := hf
  rw [Physical.choose_only]
  cases h : b.1
  · simp only [choose,h,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,p.append (k.cons _)⟩
  · simp only [choose,h,ite_true]
    exact ⟨_,rfl,p.append (q.cons _)⟩

theorem post_rule {r : Run X} {z : Log X} (h : Sim r z) (g : X → Y) :
    Sim (Physical.post r g) (post z g) := by
  obtain ⟨e,rfl,p⟩ := h
  exact ⟨e,Physical.post_only _ _,p⟩

theorem carry_rule {r : X → Run Y} {g : X → Log Y}
    (h : ∀ x, Sim (r x) (g x)) (w : W × X) :
    Sim (Physical.carry r w) (carry g w) := by
  obtain ⟨f,rfl,k⟩ := pointwise h
  exact ⟨_,Physical.carry_only (fun x => ((g x).1,f x)) w,k w.2⟩

end GMP.Execution.Bounded.Sim
