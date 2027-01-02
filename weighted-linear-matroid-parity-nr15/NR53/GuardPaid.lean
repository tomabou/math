import NR53.Guard

/-! The rank and the credits are proof objects. The code sees only
the current data and an upper bound on the depth. The per-state
test and the update must both be programs for this representation. -/
set_option autoImplicit false
namespace NR53
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {a out : I → X} {T U : I → ℝ} {test : I → Bool}

theorem Paid.guarded (rank : I → ℕ) (next : {i // test i = true} → I)
    (hu : Budget U) (ht : ∀ i, U i ≤ T i)
    (base : ∀ i, test i = false → out i = a i)
    (recurs : ∀ j, rank (next j) < rank j.val ∧ out j.val = out (next j) ∧
      U j.val + T (next j) ≤ T j.val)
    (check : Paid F a test U)
    (act : Paid F (fun i => a i.val) (fun i => a (next i)) (fun i => U i.val)) :
    Paid F (fun j : Σ i : I, {n : ℕ // rank i ≤ n} => (a j.1,j.2.val))
      (fun j => out j.1) (fun j => T j.1) := by
  obtain ⟨p,P,hp⟩ := check
  obtain ⟨b,B,hb⟩ := act
  let C := P+B+7
  refine ⟨Guard.code p b,C,?_⟩
  rintro ⟨i,n,h⟩
  change ((Guard.code p b).run (a i,n)).1 = out i ∧
    (((Guard.code p b).run (a i,n)).2 : ℝ) ≤ C*T i
  induction n generalizing i with
  | zero =>
    have t : test i = false := by
      cases e : test i with
      | false => rfl
      | true => exact ((Nat.not_lt_zero _) ((recurs ⟨i,e⟩).1.trans_le h)).elim
    rw [Guard.zero,base i t]
    refine ⟨rfl,?_⟩
    simp only [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by unfold C; push_cast; linarith)
      ((hu i).trans (ht i))
  | succ n ih =>
    have overhead : (P:ℝ)*U i + B*U i + 7 ≤ C*U i := by
      unfold C; push_cast; nlinarith [hu i]
    cases e : test i with
    | false =>
      rw [Guard.stop _ _ _ _ ((hp i).1.trans e),base i e]
      refine ⟨rfl,?_⟩
      push_cast
      apply le_trans _ (mul_le_mul_of_nonneg_left (ht i) (Nat.cast_nonneg C))
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (hu.nonneg i)
      linarith [(hp i).2]
    | true =>
      let j := (⟨i,e⟩ : {i // test i = true})
      obtain ⟨lt,eq,fee⟩ := recurs j
      have g : rank (next j) ≤ n := Nat.le_of_lt_succ (lt.trans_le h)
      obtain ⟨u,v⟩ := ih (next j) g
      have w : (b.run (a i)).1 = a (next j) := (hb j).1
      rw [Guard.go _ _ _ _ ((hp i).1.trans e),w,eq]
      refine ⟨u,?_⟩
      push_cast
      apply le_trans _ (mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg C))
      rw [mul_add]
      have t : ((b.run (a i)).2 : ℝ) ≤ B*U i := (hb j).2
      exact add_le_add (by linarith [(hp i).2]) v

end NR53
