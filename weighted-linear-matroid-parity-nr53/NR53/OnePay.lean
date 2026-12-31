import NR53.AttemptPrice
import NR53.PaidSplit
import NR53.Flush
import NR53.ShortestOne
import NR53.Amortized

/-! A flush is charged only when the pending log reaches 2P. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
section
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}
variable {P H r j : I → ℕ} {x : I → Input F} {d : I → Batch F}

def rate (s : ℝ) (x : Input F) := wideTime s x.rows (spanSize x)

omit [Field F] [DecidableEq F] in
theorem flush_bound {x : Input F} {P w : ℕ} (h : 0 < x.rows)
    (t : P^2 ≤ x.rows) (b : w ≤ 2*P) :
    narrowTime s x.rows w (spanSize x) ≤ 3*rate s x := by
  have l : (P:ℝ) ≤ Real.sqrt (x.rows:ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast t)
  have n : (0:ℝ) < x.rows := by exact_mod_cast h
  have m : (w:ℝ) ≤ 2*P := by exact_mod_cast b
  have k : (w:ℝ)/Real.sqrt x.rows ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos n)];linarith
  exact mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)+w/Real.sqrt x.rows ≤ 3)
    (by unfold wideTime;positivity)

theorem paid_flush (M : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s) (x : I → Input F) (P : I → ℕ) (d : I → Batch F)
    (pos : ∀ i, 0 < (x i).rows) (hp : ∀ i, 0 < P i) (c : ∀ i, P i^2 ≤ (x i).rows)
    (z : ∀ i, Swap.Passage (x i) (saved (d i)) (current (d i)) (pending (d i)))
    (k : ∀ i, pending (d i) ≤ 2*P i) (le : ∀ i, ((x i).rows:ℝ) ≤ T i)
    (extra : ∀ i, 2*P i ≤ pending (d i) → 3*rate s (x i) ≤ T i) :
    Paid F (fun i => (x i,P i,visible (x i) (d i)))
      (fun i => visible (x i) (flush (x i) (P i) (d i))) T := by
  have h := (Budget.of_nat pos).grow le
  let a := fun i => (x i,P i,visible (x i) (d i))
  have t := Fixed.var (F := F) (X := Input F × ℕ × Batch F × Roster × Grid F)
  have y := ((Fixed.num 2).times t.snd.fst).atMost t.snd.snd.fst.snd.snd.snd.snd.fst
  apply Paid.test (p := fun i => 2*P i ≤ pending (d i)) h (y.paid a h)
  · let L := {i // 2*P i ≤ pending (d i)}
    have e := Paid.input (F := F) (T := fun i : L => T i.val) (a := fun i : L => a i.val)
    have f := e.snd.snd.fst
    have w := (e.fst.pair (f.snd.fst.pair (e.snd.snd.snd.pair f.snd.snd.fst))).seq
      ((Swap.paid_data M Q hs (fun i : L => x i) (fun i => saved (d i))
        (fun i => current (d i)) (fun i => pending (d i)) (fun i => z i)
        (fun i => lt_of_lt_of_le (Nat.mul_pos (by decide) (hp i)) i.property)).mono
          (fun i => (flush_bound (pos i) (c i) (k i)).trans (extra i i.property)))
    have g := e.fst.fst
    apply ((g.fst.pair (g.snd.pair (f.snd.snd.fst.pair (w.pair f.fst)))).seq
      (paid_fresh (fun i : L => x i) _ _ (fun i => h i.val) (fun i => le i.val))).congr
    intro i;rw [flush,ite_eq_left i.property];rfl
  · exact (Paid.input.snd.snd).congr (by intro i;rw [flush,ite_eq_right i.property])

end

/-! Potential for a bounded length-one window. Reserve is charged
in pairs of pending rows, independently of the frequency of failures. -/
section
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
open scoped symmDiff
variable [DecidableEq F] {x : Input F} {u v : Answer}
variable {H P j : ℕ}
variable {d : Batch F}

section

def charge (s : ℝ) (x : Input F) (P H j : ℕ) (d : Batch F) : ℝ :=
  workUnit x.rows P +
    if 2*P ≤ pending (attempt x.rows H d j) then 3*rate s x else 0

def credit (s : ℝ) (x : Input F) (P H j : ℕ) (d : Batch F) : ℝ :=
  ((x.pairs-j:ℕ):ℝ) * workUnit x.rows P + reserve H d * (3*rate s x/(2*P))

def allowance (s : ℝ) (x : Input F) (P : ℕ) : ℝ := P * rate s x

variable {s : ℝ}

omit [Field F] [DecidableEq F] in
theorem rate_at_least (a : 0 < x.rows) (hs : 2 ≤ s) : (x.rows:ℝ) ≤ rate s x :=
  (box_le a (a.trans_le (show x.rows ≤ spanSize x from Nat.le_add_right _ _))
    le_rfl le_rfl (wide_cover a hs)).1

omit [Field F] [DecidableEq F] in
theorem room (a : 0 < x.rows) (hs : 2 ≤ s) (p : 0 < P) :
    (x.rows:ℝ) ≤ allowance s x P :=
  (rate_at_least a hs).trans (le_mul_of_one_le_left
    (by unfold rate wideTime;positivity) (by exact_mod_cast p))

omit [Field F] [DecidableEq F] in
theorem credit_nonneg (s : ℝ) (x : Input F) (P H j : ℕ) (d : Batch F) :
    0 ≤ credit s x P H j d := by unfold credit workUnit rate wideTime; positivity

theorem work_nonneg (r P : ℕ) : 0 ≤ workUnit r P := by unfold workUnit; positivity

theorem starts (u : Answer) (hs : 2 ≤ s) (a : 0 < x.rows) (p : 0 < P)
    (b : H ≤ P^2) :
    credit s x P H 0 (freshBatch x u 0) ≤ 4*allowance s x P := by
  have k : 0 < (P:ℝ) := by exact_mod_cast p
  have z : ((x.pairs:ℝ)*workUnit x.rows P) ≤ P*rate s x := by
    have w : (2:ℝ)*x.pairs ≤ spanSize x := by unfold spanSize;push_cast;linarith
    have g : (x.rows:ℝ)*(2*x.pairs) ≤ rate s x :=
      (mul_le_mul_of_nonneg_left w (by positivity)).trans (wide_cover a hs)
    unfold workUnit; push_cast
    rw [show (x.pairs:ℝ)*(2*P*x.rows) = P*(x.rows*(2*(x.pairs:ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left g k.le
  have t : 0 ≤ rate s x := by unfold rate wideTime;positivity
  have y : 2*(H:ℝ) * (3*rate s x/(2*P)) ≤ 3*(P*rate s x) := by
    have c : (H:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right c t]
  change ((x.pairs-0:ℕ):ℝ)*_ + ((2*(H-0)+0:ℕ):ℝ)*(3*rate s x/(2*P)) ≤ _
  simp only [Nat.sub_zero,Nat.add_zero,allowance]
  push_cast
  linarith

theorem charge_le (s : ℝ) (x : Input F) (P H j : ℕ) (d : Batch F) :
    workUnit x.rows P ≤ charge s x P H j d := by
  apply le_add_of_nonneg_right
  split
  · unfold rate wideTime;positivity
  · exact le_rfl

theorem spend (s : ℝ) (a : Running x u P H j d) (p : 0 < P) (y : j < x.pairs) :
    charge s x P H j d + credit s x P H (j+1) (round x P H j d) ≤ credit s x P H j d := by
  have t := a.charge y
  have m : x.pairs-j = x.pairs-(j+1)+1 := by omega
  have v : 0 < (P:ℝ) := by exact_mod_cast p
  unfold credit charge
  rw [m,← t]
  split
  · push_cast
    have h : 2*(P:ℝ)*(3*rate s x/(2*P)) = 3*rate s x := mul_div_cancel₀ _ (by positivity)
    linarith
  · push_cast
    linarith

end

/-! The bounded pass either returns a nonempty length-one window
or certifies that the initial solution admits no such augmentation. -/
section

def answer (x : Input F) (u : Answer) (P H : ℕ) : ℕ × Answer :=
  let d := sweep x u P H x.pairs
  (d.1,if d.1 = 0 then u else current d)

def Result (x : Input F) (u : Answer) (H : ℕ) (y : ℕ × Answer) :=
  (y.1 = 0 ∧ y.2 = u ∧ Lower x.matrix (pairsAt x u) (unitsAt x u) 3) ∨
    (Window x.matrix (pairsAt x u) (unitsAt x u) (pairsAt x y.2)
      (unitsAt x y.2) 1 y.1 ∧ y.1 ≤ H ∧
      (y.1 = H ∨ Lower x.matrix (pairsAt x y.2) (unitsAt x y.2) 3))

omit [DecidableEq F] in
theorem Prefix.stop (a : Prefix x u H x.pairs d) (m : d.1 < H) :
    Lower x.matrix (pairsAt x (current d)) (unitsAt x (current d)) 3 :=
  saturated a.valid.valid (fun i => a.closed m i i.isLt)

theorem done (v : Valid (x,u)) (p : 0 < P) (h : 0 < H) :
    Result x u H (answer x u P H) := by
  let d := sweep x u P H x.pairs
  have a : Prefix x u H x.pairs d := (pass v p H le_rfl).toPrefix
  obtain ⟨Q,t,s,b⟩ := a.chain
  change Result x u H (d.1,if d.1 = 0 then u else current d)
  by_cases e : d.1 = 0
  · left
    have q : Q = [] := List.length_eq_zero_iff.mp (b.trans e)
    subst Q
    have m : pairsAt x (current d) = pairsAt x u :=
      eq_of_subset_of_card_le (by
        have y := progressed t s
        have k := show (pairsAt x (current d) \ pairsAt x u).card = 0 from by
          unfold distance at y;simp only [List.length_nil] at y;omega
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp k)) (by simpa using t.ends.2.2.1.ge)
    have l : unitsAt x (current d) = unitsAt x u :=
      eq_of_subset_of_card_le t.ends.2.2.2.1 (by simpa using t.ends.2.2.2.2.ge)
    refine ⟨e,ite_eq_left e,?_⟩
    rw [← m,← l]
    exact a.stop (by omega)
  · right
    dsimp only
    rw [ite_eq_right e]
    exact ⟨⟨by decide,Nat.pos_of_ne_zero e,lower_one v,_,t,s,b⟩,a.budget,
      (eq_or_lt_of_le a.budget).imp_right a.stop⟩

end

end

/-! Uniform paid bounded length-one run, starting with a chart. -/
section
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}
variable (M : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s)
    (x : I → Input F) (u : I → Answer) (P H : I → ℕ)
    (pos : ∀ i, 0 < (x i).rows) (hp : ∀ i, 0 < P i) (c : ∀ i, P i^2 ≤ (x i).rows)

include M Q hs pos hp c

theorem paid_round (j : I → ℕ) (d : I → Batch F)
    (a : ∀ i, Running (x i) (u i) (P i) (H i) (j i) (d i))
    (t : ∀ i, j i < (x i).pairs) :
    Paid F (fun i => (x i,P i,H i,j i,visible (x i) (d i)))
      (fun i => visible (x i) (round (x i) (P i) (H i) (j i) (d i)))
      (fun i => charge s (x i) (P i) (H i) (j i) (d i)) := by
  let U := fun i => charge s (x i) (P i) (H i) (j i) (d i)
  let z := fun i => attempt (x i).rows (H i) (d i) (j i)
  have l := fun i => charge_le s (x i) (P i) (H i) (j i) (d i)
  have m (i : I) : ((x i).rows:ℝ) ≤ U i := (work_cover (hp i)).trans (l i)
  have input := Paid.input (T := U) (F := F)
    (a := fun i => (x i,P i,H i,j i,visible (x i) (d i)))
  have g := (input.fst.fst.fst.pair input.snd.snd).seq
    (paid_attempt x H j d P pos hp (fun i => (a i).short) l)
  have w (i : I) (e : 2*P i ≤ pending (z i)) : 3*rate s (x i) ≤ U i := by
    unfold U charge
    rw [ite_eq_left e]
    exact le_add_of_nonneg_left (work_nonneg _ _)
  exact (input.fst.pair (input.snd.fst.pair g)).seq
    (paid_flush M Q hs x P z pos hp c
      (fun i => ((a i).toPrefix.attempted (t i)).passage)
      (fun i => ((a i).diff (t i)).1) m w)

theorem paid_pass (v : ∀ i, Valid (x i,u i)) (b : ∀ i, H i ≤ P i ^ 2) :
    Paid F (fun i => (x i,u i,Swap.data (x i) (u i),P i,H i))
      (fun i => answer (x i) (u i) (P i) (H i))
      (fun i => allowance s (x i) (P i)) := by
  let a := fun i => (x i,u i,Swap.data (x i) (u i),P i,H i)
  let T := fun i => allowance s (x i) (P i)
  let n := fun i => (x i).pairs
  let D := fun i => sweep (x i) (u i) (P i) (H i)
  let U := fun i j => charge s (x i) (P i) (H i) j (D i j)
  let B := fun i j => credit s (x i) (P i) (H i) j (D i j)
  have rl := fun i => room (pos i) hs (hp i)
  have h : Budget T := (Budget.of_nat pos).grow rl
  have m (i : I) (j : ℕ) (_ : j < n i) : 1 ≤ U i j :=
    ((Budget.of_nat pos i).trans (work_cover (hp i))).trans (charge_le _ _ _ _ _ _)
  have input := Paid.input (T := T) (a := a) (F := F)
  have g := input.fst.fst
  have seed := (g.fst.pair (g.snd.pair
    (input.snd.fst.pair (input.snd.snd.fst.pair ((Fixed.num 0).paid a h))))).seq
      (paid_fresh x u _ h rl)
  have out : Paid F a (fun i => visible (x i) (D i (n i))) T := by
    apply Paid.credit (s := fun i j => visible (x i) (D i j)) h m B 4
      (fun i => by push_cast;exact starts _ hs (pos i) (hp i) (b i))
      (fun i => credit_nonneg _ _ _ _ _ _)
      (fun i j t => spend s (pass (v i) (hp i) _ (Nat.le_of_lt t)) (hp i) t)
      input.fst.fst.snd seed
    have f := Paid.input (T := fun j : Tick n => U j.1 j.2.val) (F := F)
      (a := fun j : Tick n => ((a j.1,j.2.val),visible (x j.1) (D j.1 j.2.val)))
    have y := f.fst.fst.snd.snd.snd
    exact (f.fst.fst.fst.pair (y.fst.pair (y.snd.pair (f.fst.snd.pair f.snd)))).seq
      (paid_round (I := Tick n) M Q hs (fun j => x j.1) (fun j => u j.1) (fun j => P j.1)
        (fun j => H j.1) (fun j => pos j.1) (fun j => hp j.1) (fun j => c j.1)
        (fun j => j.2.val) (fun j => D j.1 j.2.val)
        (fun j => pass (v j.1) (hp j.1) _ j.2.isLt.le) (fun j => j.2.isLt))
  have w := Fixed.var (F := F) (X := Answer × Batch F)
  exact (input.snd.fst.pair out.fst).thenFixed (w.snd.fst.pair
    (Fixed.by_test (w.snd.fst.eq (.num 0)) w.fst w.snd.snd.snd.fst)) h

end

end NR53.Ordinary.Greedy
