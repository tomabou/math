import Tests.NearGrouped
import Tests.NearCalls

/-!
# All full batches on the grouped star

The length is 2k+1. At quota one, every permitted choice of pivots leads
to exactly one successful table per group, then to one empty table
and one unsuccessful probe. The statements refer to the table and probe
routines of the actual backend.
-/

namespace GMP.NearCapacity
open GMP.Cost GMP.Outer UMP
open scoped symmDiff

/-- If the initial lower bound already reaches layer k, all earlier
layers must leave the starting selection unchanged. -/
theorem unchanged_before {n m i k : ℕ} {G : Instance (Fin n) (Fin m)}
    {K cap : ℕ → ℕ} {s u : Selection m} {xs : List (List Restart.Entry)}
    (h : Driver.Layers G.matrix K cap i s xs u)
    (start : Lower G.matrix s (Driver.dist k)) (enough : i + xs.length ≤ k) :
    u = s := by
  induction h with
  | nil => rfl
  | @cons i s t u x xs _ step _ ih =>
    have earlier : Driver.dist i < Driver.dist k := by
      simp only [List.length_cons] at enough
      unfold Driver.dist
      omega
    have cmp := start.comparison step.move.feasible
    rw [step.move.count,Nat.add_sub_cancel_left,step.move.dist] at cmp
    have none : Restart.total x = 0 := Nat.eq_zero_of_not_pos (fun pos =>
      (Nat.mul_lt_mul_of_pos_left earlier pos).not_ge cmp)
    have move := step.move
    rw [none] at move
    have eq := move.zero
    subst t
    apply ih start
    simp only [List.length_cons] at enough
    omega

namespace Star
open Finset

variable {k t p d c : ℕ} {C : ℝ} {P : Backend}

/-- From any intermediate selection there is no shorter improvement. -/
theorem lower (D : ℕ → Bool) (z : Fin p) :
    Lower (graph k t p).matrix (choose k t D z) (Driver.dist k) := by
  refine ⟨((graph k t p).feasible_iff_independent _).mp (legal _ _),?_⟩
  intro I g
  rw [distance_card]
  by_contra! lt
  have fe := ((graph k t p).feasible_iff_independent I).mpr g.1
  have larger : (choose k t D z).card < I.card := g.2 ▸ Nat.lt_succ_self _
  obtain ⟨_,_,_,_,eq⟩ := shortest D z fe larger lt.le
  exact lt.ne eq

theorem unfinished (D : ℕ → Bool) (z : Fin p)
    (gap : (choose k t D z).card < 1 + t*(k+1)) :
    ∃ g < t, D g = false := by
  by_contra! none
  have done (g : ℕ) (hg : g ∈ range t) :
      (row (choose k t D z) g).card = k+1 := by
    have hf := none g (mem_range.mp hg)
    rw [path_size D z (mem_range.mp hg)]
    split <;> simp_all
  rw [sum_rows,pad_row,card_singleton,sum_congr rfl done,sum_const,card_range,smul_eq_mul] at gap
  exact lt_irrefl _ gap

theorem ready (D : ℕ → Bool) (z : Fin p)
    (gap : (choose k t D z).card < 1 + t*(k+1)) :
    Driver.Hit (graph k t p).matrix k (choose k t D z) := by
  obtain ⟨g,hg,e⟩ := unfinished D z gap
  obtain ⟨ok,size,len⟩ := finish (k:=k) D z hg e
  refine ⟨_,⟨((graph k t p).feasible_iff_independent _).mp ok,size⟩,?_⟩
  rw [distance_card]
  exact len


theorem attained {J : Pick k t p} (z : Fin p)
    (fe : (graph k t p).Feasible J) (size : J.card = 1+t*(k+1)) :
    (graph k t p).Maximum J := by
  refine ⟨fe,fun I ok => ?_⟩
  have bound := (optimum k t z).2 I ok
  rw [count] at bound
  rw [size]
  exact bound

theorem no_hit {J : Pick k t p} (best : (graph k t p).Maximum J) :
    ¬ Driver.Hit (graph k t p).matrix k J := by
  rintro ⟨I,g,_⟩
  have bound := best.2 I (((graph k t p).feasible_iff_independent _).mpr g.1)
  rw [g.2] at bound
  omega

theorem bills (h : Capped.Laws P (graph k t p) c C)
    (short : Short (N k t p) k) (quota : Capped.cap (N k t p) k = 1)
    (D : ℕ → Bool) (z : Fin p) (size : (choose k t D z).card + d = 1+t*(k+1)) :
    ∃ I xs, (graph k t p).Maximum I ∧
      Series (Capped.wrap P) (params (N k t p) (Driver.dist k))
        (board (graph k t p) (choose k t D z)) (board (graph k t p) I) xs ∧
      xs.length = d := by
  induction d generalizing D with
  | zero =>
    have low := lower (k:=k) (t:=t) D z
    have best := attained z (legal D z) size
    obtain ⟨o,law,res,_⟩ := h.table _ _ short low
    have ok := ((graph k t p).feasible_iff_independent _).mpr law.move.feasible
    have eq : o.entry.wins = 0 := by
      have max := best.2 _ ok
      have := law.move.count
      omega
    have stay := law.move
    rw [eq] at stay
    have empty : o.entry.full = false := by
      cases f : o.entry.full
      · rfl
      have more := law.reached f
      omega
    obtain ⟨same,_⟩ := Capped.table_spec P (N k t p) (Driver.dist k)
      (board (graph k t p) (choose k t D z)) rfl
    obtain ⟨back,probe,_⟩ := h.probe _ _ short low
    refine ⟨_,[],best,.done ?_ ?_,rfl⟩
    · rw [same,res,← stay.zero,empty]
    have miss := Bool.eq_false_iff.mpr ((no_hit best).comp probe.mp)
    exact Prod.ext back miss
  | succ d ih =>
    have low := lower (k:=k) (t:=t) D z
    obtain ⟨o,law,res,_⟩ := h.table _ _ short low
    have active : o.entry.full = true := by
      cases f : o.entry.full
      · have bound := law.below f
        have eq : o.entry.wins = 0 := by omega
        have stay := law.move
        rw [eq] at stay
        obtain ⟨I,g,dist⟩ := ready (k:=k) (t:=t) D z (by omega)
        have move := Tight.of_gain g dist
        rw [stay.zero] at move
        have bad := law.residual f _ _ move
        rw [eq,zero_mul] at bad
        omega
      rfl
    have one := (law.reached active).trans quota
    have len := law.move.dist
    have change := law.move.count
    rw [one,one_mul,distance_card] at len
    rw [one] at change
    have legal' := ((graph k t p).feasible_iff_independent _).mpr law.move.feasible
    obtain ⟨g,_,_,out,_⟩ := shortest D z legal' (by omega) len.le
    rw [out] at change
    obtain ⟨I,xs,wins,tail,n⟩ := ih (Function.update D g true) (by omega)
    obtain ⟨same,_⟩ := Capped.table_spec P (N k t p) (Driver.dist k)
      (board (graph k t p) (choose k t D z)) rfl
    refine ⟨I,_,wins,.full ?_ tail,by rw [List.length_cons,n]⟩
    rw [same,res,out,active]

end Star
end GMP.NearCapacity
