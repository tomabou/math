import NR15.Tier.YaChain
set_option autoImplicit false
noncomputable section
namespace NR15.Filtered

open Classical
variable {T : Type*} [Monoid T]
  {u : ℕ → T} {A : ℕ → Prop} {g : ℕ → ℕ} {m n s : ℕ}

theorem packet_commute {a : T} (p : ∀ k < m, A k → Commute (u k) a) :
    Commute (chain u A m) a := by
  induction m with
  | zero => exact Commute.one_left _
  | succ t ih =>
    have y := ih (fun k h => p _ (Nat.lt_succ_of_lt h))
    by_cases b : A t
    · rw [taken b]
      exact y.mul_left (p t (Nat.lt_succ_self _) b)
    rw [skipped b]
    exact y

theorem packet_head
    (p : ∀ i j, i < j → j < m → A i → A j → g j < g i → Commute (u i) (u j)) :
    chain u (fun i => A i ∧ g i < s+1) m =
      chain u (fun i => A i ∧ g i < s) m * chain u (fun i => A i ∧ g i = s) m := by
  induction m with
  | zero => rw [empty,empty,empty,one_mul]
  | succ t ih =>
    have y := ih (fun i j h b => p i j h (Nat.lt_succ_of_lt b))
    rw [chain,chain,chain,y]
    by_cases f : A t
    · rcases lt_trichotomy (g t) s with a|a|a
      · have z : Commute (chain u (fun i => A i ∧ g i = s) t) (u t) := by
          apply packet_commute
          exact fun i h w => p i t h (Nat.lt_succ_self _) w.1 f (w.2.symm ▸ a)
        rw [ite_eq_left ⟨f,by omega⟩,ite_eq_left ⟨f,a⟩,
          ite_eq_right (fun h => Nat.ne_of_lt a h.2),mul_one,mul_assoc,mul_assoc,z.eq]
      · rw [ite_eq_left ⟨f,by omega⟩,ite_eq_right (fun h => Nat.ne_of_lt h.2 a),
          ite_eq_left ⟨f,a⟩,mul_one,mul_assoc]
      rw [ite_eq_right (fun h => (Nat.not_lt_of_ge a) h.2),
        ite_eq_right (fun h => (Nat.not_lt_of_ge (Nat.le_of_lt a)) h.2),
        ite_eq_right (fun h => Nat.ne_of_gt a h.2),mul_one,mul_one,mul_one]
    simp [f]

theorem packets (p : ∀ i j, i < j → j < m → A i → A j → g j < g i → Commute (u i) (u j))
    (b : ∀ i < m, A i → g i < n) :
    chain u A m = chain (fun s => chain u (fun i => A i ∧ g i = s) m) (fun _ => True) n := by
  rw [same (B:=fun i => A i ∧ g i < n) (fun i h => ⟨fun a => ⟨a,b i h a⟩,And.left⟩)]
  clear b
  induction n with
  | zero => exact vacant (fun i _ e => Nat.not_lt_zero _ e.2)
  | succ n ih =>
    rw [packet_head p,ih,taken trivial]

end NR15.Filtered

