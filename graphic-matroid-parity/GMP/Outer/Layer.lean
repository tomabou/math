import GMP.Outer.Laws

/-! # One short layer, including every underfilled-table restart -/

namespace GMP.Outer

open GMP.Driver GMP.Cost UMP

variable {n m c k i f : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

theorem Laws.visits (h : Laws p G c C) (range : Short n k) (hs : Lower G.matrix s (Driver.dist k))
    (room : n < 2 * (s.card + f)) (j : ℕ) :
    let z := untilFrom (fun _ => Outer.visit p (params n (Driver.dist k))) f j (board G s)
    ∃ xs t, LayerLaw G.matrix (Policy.K n) (Policy.cap n) k s xs t ∧
      0 < xs.length ∧ z.1 = board G t ∧
      (z.2 : ℝ) ≤ (2*C + 8) * xs.length * rate n m c (Driver.dist k) := by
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

theorem layer_budget {a b d : ℕ} {R : ℝ} (positive : 0 < d)
    (one : 1 ≤ R) (width : Time.W n ≤ R)
    (setup : a ≤ 53000 + 1200 * Time.width n)
    (loop : (b : ℝ) ≤ (2*C + 8) * d * R) :
    ((3+(a+(3+b+1)+1)+1+2 : ℕ) : ℝ) ≤ factor C * d * R := by
  have g : (a : ℝ) ≤ 53000 + 1200 * Time.W n := by
    unfold Time.W
    exact_mod_cast setup
  have e : R ≤ (d:ℝ)*R :=
    le_mul_of_one_le_left (zero_le_one.trans one) (by exact_mod_cast positive)
  unfold factor
  push_cast
  linarith only [one,width,loop,g,e]

theorem Laws.phase (h : Laws p G c C) (range : Short n (i+1))
    (hs : Lower G.matrix s (Driver.dist (i+1))) :
    let z := Outer.phase p i (board G s)
    ∃ xs t, LayerLaw G.matrix (Policy.K n) (Policy.cap n) (i+1) s xs t ∧
      z.1 = board G t ∧
      ((z.2+2 : ℕ) : ℝ) ≤ factor C * xs.length * rate n m c (Driver.dist (i+1)) := by
  have len : 0 < Driver.dist (i+1) := Nat.succ_pos _
  obtain ⟨config,setup⟩ := configure_spec h.vertices len
  obtain ⟨xs,t,law,pos,last,time⟩ := h.visits range hs (f := n/2+1) (by omega) 0
  have vertices : (board G s).1.1 = n := rfl
  simp only [Outer.phase,Cost.bind,lengthAt_eq,vertices,config,fuel_eq,
    Outer.visits,repeatUntil]
  exact ⟨xs,t,law,last,layer_budget pos (one_rate h.vertices h.labels _ _)
    (width_rate h.labels _ _ _) setup time⟩

end GMP.Outer
