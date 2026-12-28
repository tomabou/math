import GMP.Outer.Layer

/-! # Iterating the actual number of short layers -/

namespace GMP.Outer

open GMP.Driver GMP.Cost UMP

variable {n m c i f : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

theorem short_index (h : i + (f+1) ≤ layerCount n) : Short n (i+1) := by
  unfold Short Driver.dist
  unfold layerCount at h
  exact ⟨Nat.succ_pos _,by omega⟩

/-- A costed short history can be followed by any valid continuation.
The control increments are charged to the corresponding completed layer.
There is one extra successful loop-bound test at completion. -/
theorem Laws.walk (h : Laws p G c C) (hs : Lower G.matrix s (Driver.dist (i+1)))
    (range : i+f ≤ layerCount n) :
    let z := loopFrom (Outer.phase p) f i (board G s)
    ∃ xs t work, Layers G.matrix (Policy.K n) (Policy.cap n) (i+1) s xs t ∧
      xs.length = f ∧ z.1 = board G t ∧ z.2 = 1+work ∧
      ∀ tail price, Priced n m c (factor C) tail price →
        Priced n m c (factor C) (Log.phases (i+1) xs tail) (work+price) := by
  induction f generalizing i s with
  | zero =>
    rw [loopFrom]
    exact ⟨[],s,0,.nil hs,rfl,rfl,rfl,by intro tail price paid; rw [Nat.zero_add]; exact paid⟩
  | succ f ih =>
    have ready := short_index range
    obtain ⟨x,t,law,out,price⟩ := h.phase ready hs
    obtain ⟨xs,u,work,rest,len,endBoard,cost,extend⟩ := ih law.next (by omega)
    rw [loopFrom,out]
    let bill := (Outer.phase p i (board G s)).2+2
    refine ⟨x::xs,u,bill+work,.cons hs law rest,congrArg Nat.succ len,endBoard,?_,?_⟩
    · change bill + _ = _
      rw [cost]
      omega
    intro tail other paid
    rw [Log.phases,Nat.add_assoc bill work other]
    exact (extend tail other paid).cons (Nat.succ_pos _)
      (ready.2.trans (Nat.sqrt_le_self n)) price

theorem Laws.short (h : Laws p G c C) (hs : Lower G.matrix s 3) :
    let z := Outer.short p (board G s)
    ∃ xs t work, Layers G.matrix (Policy.K n) (Policy.cap n) 1 s xs t ∧
      xs.length = layerCount n ∧ z.1 = board G t ∧ z.2 = (count n).2 + 2 + work ∧
      ∀ tail price, Priced n m c (factor C) tail price →
        Priced n m c (factor C) (Log.phases 1 xs tail) (work+price) := by
  obtain ⟨xs,t,work,history,len,out,cost,extend⟩ :=
    h.walk (i := 0) (f := layerCount n) hs (by omega)
  have vertices : (board G s).1.1 = n := rfl
  simp only [Outer.short,Cost.bind,vertices,(count_spec n).1,loop]
  exact ⟨xs,t,work,history,len,out,by rw [cost]; omega,extend⟩

theorem long_of_layers {xs : List (List Restart.Entry)} {t : Selection m}
    (h : Layers G.matrix (Policy.K n) (Policy.cap n) 1 s xs t)
    (len : xs.length = layerCount n) :
    Lower G.matrix t (Nat.sqrt n + 1) := by
  have last := h.finish
  rw [len] at last
  exact ⟨last.feasible,fun u hu => (Driver.cutoff n).trans_le (last.length u hu)⟩

end GMP.Outer
