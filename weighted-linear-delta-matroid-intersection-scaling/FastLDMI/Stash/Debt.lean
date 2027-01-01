import FastLDMI.Stash.Demand

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}


omit [Fintype V] in
theorem debt_nil (D : Finset V) (M : ℕ) : debt D M [] = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using (paid D M []).finite

omit [Fintype V] in
theorem debt_cons (e : Trace V) (X : List (Trace V)) :
    debt D M X ≤ debt D M (e::X) := (Demand.skip (o:=e) (paid ..)).le

omit [Fintype V] in
theorem debt_tail (X : List (Trace V)) : debt D M X.tail ≤ debt D M X := by
  cases X with
  | nil => exact le_rfl
  | cons o s => exact debt_cons .. 

omit [Fintype V] in
theorem debt_append (X Y : List (Trace V)) : debt D M Y ≤ debt D M (X++Y) := by
  induction X with
  | nil => exact le_rfl
  | cons o r ih => exact ih.trans (debt_cons ..)

omit [Fintype V] in
theorem Ready.cons (h : Ready D M a (e::X)) : Ready D M a X :=
  fun _ t => h _ (List.mem_cons_of_mem _ t)

omit [Fintype V] in
theorem Demand.cut (h : Demand D M X n) : n ≤ debt D M X.tail + M^2 := by
  induction h with
  | nil => exact Nat.zero_le _
  | skip t => exact t.le.trans (Nat.le_add_right ..)
  | @claim X Y n a d p pos ok b t ih =>
    cases X with
    | nil =>
      simp only [heat,Nat.zero_sub,mul_zero] at b
      have := Nat.le_mul_of_pos_left d pos
      rw [List.nil_append]
      omega
    | cons e X =>
      obtain ⟨r,u,_⟩ := ok e (List.mem_cons_self ..)
      have c : M^3 ≤ a*M^2 := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (r.le.trans u)
      have k : a*(d-M^2) ≤ M^3*(heat X (p+e.len)-4) := by
        have v : heat (e::X) p-4 ≤ 1+(heat X (p+e.len)-4) := by
          rw [heat]; unfold Parcel.bill; split <;> omega
        have w := b.trans (Nat.mul_le_mul_left _ v)
        rw [mul_add,mul_one] at w
        rw [Nat.mul_sub]; omega
      have g := (Demand.claim pos ok.cons k t).le
      rw [List.cons_append,List.tail_cons]; omega

omit [Fintype V] in
theorem debt_lost (X : List (Trace V)) : debt D M X ≤ debt D M X.tail + M^2 :=
  (paid D M X).cut

omit [Fintype V] in
theorem small (h : ∀ o ∈ X, o.scope.card ≤ M) : debt D M X = 0 := by
  have t : Demand D M X (debt D M X) := paid ..
  generalize debt D M X = u at *
  induction t with
  | nil => rfl
  | skip _ ih => exact ih fun _ r => h _ (List.mem_cons_of_mem _ r)
  | @claim X Y n a d p pos b bill _ ih =>
    have g : X = [] := by
      cases X with
      | nil => rfl
      | cons o X =>
        have u := (b _ (List.mem_cons_self ..)).1
        exact (u.not_ge (h o (by simp))).elim
    subst X
    simp only [heat,Nat.zero_sub,mul_zero] at bill
    have := Nat.le_mul_of_pos_left d pos
    rw [List.nil_append] at h
    rw [ih h];omega


end
end FastLDMI.Stash
