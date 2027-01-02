import NR15.WP.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

/-- The reverse scan of all rows projected to just one class. The
arbitrary interleaving of rows of other classes is represented by
the no-op transitions. -/
structure Sweep (D : Finset ℕ) (A : Columns F) (n : ℕ)
    (cur : ℕ → Ref F) (hit : ℕ → Bool) : Prop where
  test : ∀ i < n, i ∈ D → (hit i = true ↔ readAt A (cur (i+1)) i ≠ 0)
  step : ∀ i < n, cur i = if i ∈ D ∧ hit i then direct F i else cur (i+1)

variable {cur : ℕ → Ref F} {hit : ℕ → Bool}

theorem Sweep.lower (g : Sweep D A (n+1) cur hit) : Sweep D A n cur hit :=
  ⟨fun i h => g.test i (Nat.lt_succ_of_lt h),fun i h => g.step i (Nat.lt_succ_of_lt h)⟩

theorem Sweep.preserve (g : Sweep D A (n+1) cur hit) (k : i ∈ D → hit i = false)
    (e : i = n) : cur n = cur (n+1) := by
  subst i; rw [g.step n (by omega),ite_eq_right (by rintro ⟨w,v⟩; simp [k w] at v)]

theorem Sweep.resolve (g : DP.Open R V A) (dr : D ⊆ R) (dv : D ⊆ V)
    (u : Sweep D A n cur hit) (w : Chain D A a P)
    (m : ∀ j ∈ D, a j = readAt A (cur n) j) (l : ∀ j ∈ D, n ≤ j → a j = 0) :
    ∀ j ∈ D, j < n → (j ∈ P ↔ hit j = true) := by
  induction n generalizing P a with
  | zero => intros;omega
  | succ n ih =>
    have t (h : n ∈ D) : hit n = true ↔ a n ≠ 0 := by
      rw [u.test _ (by omega) h,m _ h]
    by_cases x : n ∈ D ∧ a n ≠ 0
    · have he := (t x.1).mpr x.2
      have r := u.step n (by omega)
      rw [ite_eq_left (And.intro x.1 he)] at r
      cases w with
      | done z => exact False.elim (x.2 (z n x.1))
      | @step a i Q v e b k =>
        have h : i = n := by
          have z : i < n+1 := lt_of_not_ge fun le => e (l i v le)
          have y : n ≤ i := le_of_not_gt fun lt => x.2 (b _ x.1 lt)
          omega
        subst i
        have d := ih u.lower k (fun j hj => by rw [r,read_direct g (dv v) (dr hj)])
          (fun j hj => g.dag _ (dv v) _ (dr hj))
        intro j hj h
        rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
        · exact iff_of_true (mem_insert_self ..) he
        rw [mem_insert,or_iff_right lt.ne,d j hj lt]
    have no (y : n ∈ D) : hit n = false :=
      Bool.eq_false_iff.mpr fun e => x ⟨y,(t y).mp e⟩
    have r := u.preserve no rfl
    have lt (j : ℕ) (hj : j ∈ D) (z : n ≤ j) : a j = 0 := by
      rcases z.eq_or_lt with rfl|ls
      · exact by_contra fun e => x ⟨hj,e⟩
      exact l _ hj ls
    have d := ih u.lower w (fun j hj => by rw [r,m j hj]) lt
    intro j hj h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with eq|ls
    · subst j; simp [no hj,(w.early g.dag dr dv lt).notMem]
    exact d _ hj ls

end Atlas
end NR15.WP
