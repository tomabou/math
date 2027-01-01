import WLMI.WeightBits.SetupBits

/-!
# Compositional bounds for the setup recorder

The condition records only literal parameters and one operand per
multiplication. This lets an arbitrary handle be passed through a
constructor without an extra bound on the handle.
-/

namespace WLMI.Setup
open WeightBits.SetupBits

variable {X Y Z : SortTag} {k t : ℕ} {x : X.El} {p : Gen X Y}

def SafeGen (k : ℕ) (p : Gen X Y) (x : X.El) := Allowed k (history p x)

namespace SafeGen

theorem mono (h : SafeGen k p x) (ht : k ≤ t) : SafeGen t p x :=
  fun a ha => (h a ha).trans (Nat.pow_le_pow_right (by decide) ht)

@[simp] theorem atom {a : Prim X Y} :
    SafeGen k (.atom a) x ↔ charge a x ≤ 2^k := by
  simp [SafeGen,history,Allowed,atomTick]

@[simp] theorem seq {q : Gen Y Z} :
    SafeGen k (p.seq q) x ↔ SafeGen k p x ∧ SafeGen k q (p.run x).1 := by
  rw [SafeGen,history,Allowed.append]; rfl

@[simp] theorem pair {q : Gen X Z} :
    SafeGen k (p.pair q) x ↔ SafeGen k p x ∧ SafeGen k q x := by
  rw [SafeGen,history,Allowed.append]; rfl

theorem branch {b : Gen X .bit} {q : Gen X Y} :
    SafeGen k (b.branch p q) x ↔ SafeGen k b x ∧
      if (b.run x).1 then SafeGen k p x else SafeGen k q x := by
  rw [SafeGen,history,Allowed.append]
  split <;> rfl

theorem iter {α : Type} {f : ℕ → α → α × ℕ} {lf : ℕ → α → List Tick}
    {v : α × ℕ} {init : List Tick} {n : ℕ} {u : ℕ → α}
    (h : Allowed k init) (hv : v.1 = u 0)
    (hs : ∀ i < n, (f i (u i)).1 = u (i+1) ∧ Allowed k (lf i (u i))) :
    (Gen.iterations f v n).1 = u n ∧ Allowed k (iterTrace f lf v init n) := by
  induction n with
  | zero => exact ⟨hv,h⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    simp only [Gen.iterations,Model.addCost,iterTrace,Allowed.append,ha]
    exact ⟨(hs n (by omega)).1,⟨hb,by simp [Allowed]⟩,(hs n (by omega)).2⟩

theorem fold {d : Gen X .num} {z : Gen X Y} {f : Gen (X ⊠ₛ .num ⊠ₛ Y) Y}
    {n : ℕ} {u : ℕ → Y.El}
    (hd : SafeGen k d x) (hz : SafeGen k z x)
    (hn : (d.run x).1 = n) (hv : (z.run x).1 = u 0)
    (hs : ∀ i < n, (f.run (x,i,u i)).1 = u (i+1) ∧ SafeGen k f (x,i,u i)) :
    SafeGen k (.fold d z f) x := by
  rw [SafeGen,history,Allowed.append,hn]
  refine ⟨hd,?_⟩
  exact (iter (lf:=fun i y => history f (x,i,y)) (f:=fun i y => f.run (x,i,y))
    (v:=z.run x) (u:=u) (n:=n) hz hv hs).2

end SafeGen
end WLMI.Setup
