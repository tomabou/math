import GMP.Capped.Laws
import GMP.Outer.Walk

/-!
# Restart induction for the clipped table quota

The operational loops are precisely Outer.visits, Outer.phase
and Outer.short with the checked adapter at their backend.
-/

namespace GMP.Capped

open GMP.Driver GMP.Cost UMP
open GMP.Outer (Backend board Short rate factor one_rate width_rate layer_budget
  configure_spec fuel_eq lengthAt_eq short_index count count_spec Priced)

variable {n m c k i f : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

theorem Laws.visits (h : Laws p G c C) (range : Short n k) (hs : Lower G.matrix s (Driver.dist k))
    (room : n < 2 * (s.card + f)) (j : ℕ) :
    let z := untilFrom (fun _ => Outer.visit (wrap p) (Outer.params n (Driver.dist k))) f j (board G s)
    ∃ xs t, LayerLaw G.matrix (Policy.K n) (Capped.cap n) k s xs t ∧
      0 < xs.length ∧ z.1 = board G t ∧
      (z.2 : ℝ) ≤ (2*(C+9) + 8) * xs.length * rate n m c (Driver.dist k) := by
  induction f generalizing s j with
  | zero =>
    have := hs.feasible.bound
    omega
  | succ f ih =>
    obtain ⟨o,stop,law,value,price⟩ := h.visit range hs
    have reached := fun he => (law.table.reached he).ge
    rw [untilFrom,value]
    cases stop with
    | true =>
      simp only [ite_true]
      refine ⟨[o.entry],o.chosen,⟨?_,law.table.move,law.advance rfl⟩,by simp,rfl,?_⟩
      · exact .cons (by simp) reached (fun _ => Nat.zero_le _) .nil
      · simp only [Nat.cast_add,Nat.cast_ofNat,List.length_singleton,Nat.cast_one,mul_one]
        linarith only [price]
    | false =>
      have progress := law.progress rfl
      have next := law.table.move.lower hs
      have enough : n < 2 * (o.chosen.card + f) := by
        have := law.table.move.count
        omega
      obtain ⟨xs,t,tail,_,last,time⟩ := ih next enough (j+1)
      simp only [Bool.false_eq_true,ite_false]
      refine ⟨o.entry :: xs,t,⟨?_,?_,tail.next⟩,by simp,last,?_⟩
      · exact .cons (fun _ => progress) reached
          (fun he => law.table.residual he _ _ tail.move) tail.schedule
      · exact (law.table.move.append tail.move hs).2
      · simp only [Nat.cast_add,Nat.cast_ofNat,List.length_cons,Nat.cast_one]
        linarith only [price,time]

theorem Laws.phase (h : Laws p G c C) (range : Short n (i+1))
    (hs : Lower G.matrix s (Driver.dist (i+1))) :
    let z := Outer.phase (wrap p) i (board G s)
    ∃ xs t, LayerLaw G.matrix (Policy.K n) (Capped.cap n) (i+1) s xs t ∧
      z.1 = board G t ∧
      ((z.2+2 : ℕ) : ℝ) ≤ factor (C+9) * xs.length * rate n m c (Driver.dist (i+1)) := by
  have len : 0 < Driver.dist (i+1) := Nat.succ_pos _
  obtain ⟨config,setup⟩ := configure_spec h.vertices len
  obtain ⟨xs,t,law,pos,last,time⟩ := h.visits range hs (f := n/2+1) (by omega) 0
  have vertices : (board G s).1.1 = n := rfl
  simp only [Outer.phase,Cost.bind,lengthAt_eq,vertices,config,fuel_eq,
    Outer.visits,repeatUntil]
  exact ⟨xs,t,law,last,layer_budget pos (one_rate h.vertices h.labels _ _)
    (width_rate h.labels _ _ _) setup time⟩

/-- A costed short history can be followed by any valid continuation.
The control increments are charged to the corresponding completed layer.
There is one extra successful loop-bound test at completion. -/
theorem Laws.walk (h : Laws p G c C) (hs : Lower G.matrix s (Driver.dist (i+1)))
    (range : i+f ≤ layerCount n) :
    let z := loopFrom (Outer.phase (wrap p)) f i (board G s)
    ∃ xs t work, Layers G.matrix (Policy.K n) (Capped.cap n) (i+1) s xs t ∧
      xs.length = f ∧ z.1 = board G t ∧ z.2 = 1+work ∧
      ∀ tail price, Priced n m c (factor (C+9)) tail price →
        Priced n m c (factor (C+9)) (Log.phases (i+1) xs tail) (work+price) := by
  induction f generalizing i s with
  | zero =>
    rw [loopFrom]
    exact ⟨[],s,0,.nil hs,rfl,rfl,rfl,by intro tail price paid; rw [Nat.zero_add]; exact paid⟩
  | succ f ih =>
    have ready := short_index range
    obtain ⟨x,t,law,out,price⟩ := h.phase ready hs
    obtain ⟨xs,u,work,rest,len,endBoard,cost,extend⟩ := ih law.next (by omega)
    rw [loopFrom,out]
    let bill := (Outer.phase (wrap p) i (board G s)).2+2
    refine ⟨x::xs,u,bill+work,.cons hs law rest,congrArg Nat.succ len,endBoard,?_,?_⟩
    · change bill + _ = _
      rw [cost]
      omega
    intro tail other paid
    rw [Log.phases,Nat.add_assoc bill work other]
    exact (extend tail other paid).cons (Nat.succ_pos _)
      (ready.2.trans (Nat.sqrt_le_self n)) price

theorem Laws.short (h : Laws p G c C) (hs : Lower G.matrix s 3) :
    let z := Outer.short (wrap p) (board G s)
    ∃ xs t work, Layers G.matrix (Policy.K n) (Capped.cap n) 1 s xs t ∧
      xs.length = layerCount n ∧ z.1 = board G t ∧ z.2 = (count n).2 + 2 + work ∧
      ∀ tail price, Priced n m c (factor (C+9)) tail price →
        Priced n m c (factor (C+9)) (Log.phases 1 xs tail) (work+price) := by
  obtain ⟨xs,t,work,history,len,out,cost,extend⟩ :=
    h.walk (i := 0) (f := layerCount n) hs (by omega)
  have vertices : (board G s).1.1 = n := rfl
  simp only [Outer.short,Cost.bind,vertices,(count_spec n).1,loop]
  exact ⟨xs,t,work,history,len,out,by rw [cost]; omega,extend⟩

theorem long_of_layers {xs : List (List Restart.Entry)} {t : Selection m}
    (h : Layers G.matrix (Policy.K n) (Capped.cap n) 1 s xs t)
    (len : xs.length = layerCount n) :
    Lower G.matrix t (Nat.sqrt n + 1) := by
  have last := h.finish
  rw [len] at last
  exact ⟨last.feasible,fun u hu => (Driver.cutoff n).trans_le (last.length u hu)⟩

end GMP.Capped
