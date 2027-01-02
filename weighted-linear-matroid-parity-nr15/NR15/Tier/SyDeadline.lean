import NR15.Tier.SyProgress
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F]

def limit (n k : ℕ) (z : ℤ) :=
  if k = 0 then n else if k = 1 then z.toNat else (z.toNat + 1)/2

def tick (n k t : ℕ) (a r : Arc F) :=
  if probe a.2 r.2 = 0 then n else limit n k (slack a r t)

def scanTo (A : ArrayIn F) (t : ℕ) (r : Arc F) (k n : ℕ) :=
  scan n (fun i s => min s (tick n k t (A.2 i) r))

theorem scan_le : d ≤ scanTo A t r k n l ↔
    d ≤ n ∧ ∀ i < l, d ≤ tick n k t (A.2 i) r := by
  induction l with
  | zero => simp [scanTo,scan]
  | succ l ih =>
    change d ≤ min (scanTo A t r k n l) _ ↔ _
    rw [le_min_iff,ih,Nat.forall_lt_succ_right,and_assoc]

theorem Safe.deadline (h : Safe A r t k d) (a : d ≤ n) (p : k ≤ 2) :
    d ≤ scanTo A t r k n A.1 ∧
    (d = scanTo A t r k n A.1 ↔ d = n ∨ Touch A r t k d) := by
  have u : d ≤ scanTo A t r k n A.1 := by
    refine scan_le.mpr ⟨a,fun i q => ?_⟩
    rw [tick]
    split
    · exact a
    next b =>
      have y := h i q b
      interval_cases k <;> norm_num [limit] at * <;> omega
  refine ⟨u,?_⟩
  constructor
  · intro v
    by_cases b : d = n
    · exact .inl b
    right
    by_contra z
    have y : d+1 ≤ scanTo A t r k n A.1 := by
      refine scan_le.mpr ⟨by omega,fun i q => ?_⟩
      rw [tick]
      split
      · omega
      next c =>
        have m := h i q c
        have w : 0 < k → slack (A.2 i) r t ≠ ↑(k*d) := by
          intro l g
          apply z
          exact ⟨l,i,q,value_ne.mpr ⟨by rw [total_slack,g,sub_self],c⟩⟩
        interval_cases k <;> norm_num [limit] at * <;> omega
    omega
  rintro (a|⟨b,r₀⟩)
  · exact le_antisymm u (a ▸ (scan_le.mp le_rfl).1)
  obtain ⟨i,v,w,c⟩ := r₀.witness
  rw [total_slack,sub_eq_zero] at w
  have q := (scan_le.mp (le_refl (scanTo A t r k n A.1))).2 i v
  change probe (A.2 i).2 r.2 ≠ 0 at c
  rw [tick,ite_eq_right c,w] at q
  interval_cases k <;> norm_num [limit] at * <;> omega

end NR15.Solo
