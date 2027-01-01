import WLMI.Random.Random
import WLMI.Language.Meter
import WLMI.Algebra.Padding
import WLMI.Fallback.SolverCost

section
/-! # Error reduction by independent trials, in natural numbers -/
namespace WLMI.LV
variable {m a d r : ℕ}

theorem binom_bound (m j : ℕ) : (m+j) * m^j ≤ m * (m+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = ((m+(j+1))*m)*m^j := by ring
      _ ≤ ((m+j)*(m+1))*m^j := by apply Nat.mul_le_mul_right; nlinarith
      _ = (m+j)*m^j*(m+1) := by ring
      _ ≤ (m*(m+1)^j)*(m+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem halve (hm : 0 < m) (had : a ≤ d) (h : m*a + d ≤ m*d) :
    2 * a^m ≤ d^m := by
  have h₁ : (m+1)*a ≤ m*d := by rw [Nat.succ_mul]; omega
  have h₂ : 2*m^m ≤ (m+1)^m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,show m*2=m+m by omega]
    exact binom_bound _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n := m))
  calc
    _ = 2*m^m*a^m := by ring
    _ ≤ (m+1)^m*a^m := Nat.mul_le_mul_right _ h₂
    _ ≤ _ := by rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h₁ _

def logR (r : ℕ) : ℕ := Nat.clog 2 (2*r)
def rounds (m r : ℕ) : ℕ := m * (2*logR r)

theorem amplify (r : ℕ) (hm : 0 < m) (had : a ≤ d) (h : m*a + d ≤ m*d) :
    (2*r)^2 * a^(rounds m r) ≤ d^(rounds m r) := by
  have hp := Nat.pow_le_pow_left (halve hm had h) (2*logR r)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hp
  apply le_trans _ hp
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm (2 : ℕ) (logR r),pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

end WLMI.LV
end

/-! # Running and checking independent attempts

The loop skips all remaining calls of the trial routine after its first
success. The deterministic fallback is evaluated only on the failure branch.
-/
noncomputable section
namespace WLMI.LV
open Model
variable {K X Y Ω : Type} [Field K] [DecidableEq K] {l m r t u : ℕ}

def retain (a b : Option Y) : Option Y := match b with
  | none => a
  | some y => some y

def first (f : Fin l → Option Y) (xs : List (Fin l)) :=
  xs.foldr (fun i y => retain (f i) y) none

theorem first_none (f : Fin l → Option Y) (xs : List (Fin l)) :
    first f xs = none ↔ ∀ i ∈ xs, f i = none := by
  induction xs with
  | nil => simp [first]
  | cons i xs ih =>
    change retain _ (first f xs) = none ↔ _
    rw [List.forall_mem_cons,← ih]
    cases first f xs <;> simp [retain]

theorem first_some (f : Fin l → Option Y) (xs : List (Fin l)) (y : Y)
    (h : first f xs = some y) : ∃ i, f i = some y := by
  induction xs with
  | nil => cases h
  | cons i xs ih =>
    change retain _ (first f xs) = some y at h
    cases hx : first f xs with
    | none => rw [hx] at h; exact ⟨_,h⟩
    | some z =>
      rw [hx] at h
      exact ih (hx.trans h)

abbrev TrialIn (X Ω Y : Type) (l : ℕ) := (X × (Fin l → Ω)) × Fin l × Option Y

def prepare : Build K (fun v : TrialIn X Ω Y l => (v.1.1,v.1.2 v.2.1)) 16 :=
  Build.limit (Build.pair (Build.atom .fst).proj₁
    (Build.read (Build.atom .fst).proj₂ (Build.atom .snd).proj₁)) (by decide)

def step (p : Program K X (Option Y) Ω) :
    Cmd K (TrialIn X Ω Y l) (Option Y) :=
  .option (.seq (.atom .snd) (.atom .snd)) (.seq prepare.program p.code)
    (.seq (.atom .snd) (.atom .some))

def batch (p : Program K X (Option Y) Ω) (l : ℕ) :
    Cmd K (X × (Fin l → Ω)) (Option Y) :=
  .fold l (.atom .nil) (step p)

def retry (p : Program K X (Option Y) Ω) (q : Cmd K X Y) (l : ℕ) :
    Program K X Y (Fin l → Ω) :=
  ⟨.array l p.coins, .option (batch p l) (.seq (.atom .fst) q) (.atom .snd)⟩

def Safe (p : Program K X (Option Y) Ω) (x : X) (P : Y → Prop) :=
  ∀ w y, (p.run x w).1 = some y → P y

def Fast (p : Program K X (Option Y) Ω) (x : X) (t : ℕ) :=
  ∀ w, (p.run x w).2 ≤ t

variable {p : Program K X (Option Y) Ω} {q : Cmd K X Y} {x : X} {P : Y → Prop}

theorem step_spec (hp : Fast p x t) (w : Fin l → Ω) (i : Fin l) (z : Option Y) :
    ((step p).run ((x,w),i,z)).1 = retain (p.run x (w i)).1 z ∧
    ((step p).run ((x,w),i,z)).2 ≤ t+20 := by
  have a := prepare (K := K) (Y := Y) |>.spec ((x,w),i,z)
  have h := hp (w i)
  simp only [Program.run,addCost] at h
  cases z <;>
    simp only [step,Cmd.run,Atom.ticks,addCost,retain,Program.run,a.1] <;>
    exact ⟨trivial, by omega⟩

theorem batch_spec (hp : Fast p x t) (w : Fin l → Ω) :
    ((batch p l).run (x,w)).1 =
      first (fun i => (p.run x (w i)).1) (List.finRange l) ∧
    ((batch p l).run (x,w)).2 ≤ 2+l*(t+23) := by
  have h := Build.fold_spec
    (f := fun i y => (step p).run ((x,w),i,y))
    (g := fun i y => retain (p.run x (w i)).1 y)
    (v := (none,1)) (y := none) (a := 1) ⟨rfl,le_rfl⟩
    (step_spec hp w) (List.finRange l)
  unfold batch
  rw [Cmd.run,Cmd.run]
  rw [List.length_finRange, Nat.add_assoc t 20, show 20+3=23 from rfl] at h
  exact ⟨h.1, show 1+_ ≤ _ from by have := h.2; simp only [Atom.ticks]; omega⟩

def overhead (l t : ℕ) := 10 + l*(2*t+26)

theorem retry_spec (hs : Safe p x P) (hp : Fast p x t)
    (hq : P (q.run x).1 ∧ (q.run x).2 ≤ u) (w : Fin l → Ω) :
    P ((retry p q l).run x w).1 ∧
    ((retry p q l).run x w).2 ≤ overhead l t +
      if ∀ i, (p.run x (w i)).1 = none then u else 0 := by
  have a := batch_spec hp w
  have hf : ((batch p l).run (x,w)).1 = none ↔ ∀ i, (p.run x (w i)).1 = none := by
    rw [a.1,first_none]
    simp
  have hc : l*p.coins.cost ≤ l*t := by
    cases l with
    | zero => simp
    | succ j =>
      apply Nat.mul_le_mul_left
      have z := hp (w 0)
      simp only [Program.run,addCost] at z
      omega
  unfold retry overhead
  rw [Program.run,Cmd.run]
  simp only [Source.cost,addCost]
  cases hb : ((batch p l).run (x,w)).1 with
  | none =>
    rw [ite_eq_left (hf.mp hb)]
    simp only [Cmd.run,Atom.ticks,addCost]
    refine ⟨hq.1,?_⟩
    have ht := a.2
    ring_nf at ht ⊢
    omega
  | some y =>
    rw [ite_eq_right (mt hf.mpr (by simp [hb]))]
    simp only [Cmd.run,Atom.ticks]
    obtain ⟨i,hi⟩ := first_some _ _ _ (a.1.symm.trans hb)
    refine ⟨hs (w i) y hi,?_⟩
    have ht := a.2
    ring_nf at ht ⊢
    omega

/-- The chance of a usable output is at least 1/m. -/
def Success [Fintype Ω] (p : Program K X (Option Y) Ω) (x : X) (m : ℕ) :=
  m * mass (fun w => (p.run x w).1 = none) + Fintype.card Ω ≤ m * Fintype.card Ω

theorem total [Fintype Ω] (hs : Safe p x P) (hp : Fast p x t)
    (hq : P (q.run x).1 ∧ (q.run x).2 ≤ u)
    (hm : 0 < m) (ha : Success p x m)
    {extra : ℕ} (he : u ≤ (2*r)^2 * extra) :
    (∀ w, ∃ y time, (retry p q (rounds m r)).run x w = (y,time) ∧ P y ∧
        time ≤ overhead (rounds m r) t + u) ∧
    (retry p q (rounds m r)).expect x ≤ (↑(overhead (rounds m r) t + extra) : ℝ) := by
  constructor
  · intro w
    obtain ⟨h,h'⟩ := retry_spec hs hp hq w
    refine ⟨_,_,rfl,h,h'.trans ?_⟩
    split <;> omega
  · apply Program.mean_le
    let Q := fun w => (p.run x w).1 = none
    have h := sum_bound (fun w => ((retry p q (rounds m r)).run x w).2)
      (fun w => ∀ i, Q (w i)) (m := overhead (rounds m r) t) (n := u)
      (fun w => (retry_spec hs hp hq w).2)
    apply h.trans
    rw [all_mass,Nat.mul_add,Fintype.card_fun,Fintype.card_fin]
    apply Nat.add_le_add_left
    calc
      _ ≤ mass Q ^ rounds m r * ((2*r)^2 * extra) := Nat.mul_le_mul_left _ he
      _ = (2*r)^2 * mass Q ^ rounds m r * extra := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (amplify r hm (mass_le Q) ha)

end WLMI.LV
end

/-! # Uniform costs for weighted linear matroid intersection -/
noncomputable section
namespace WLMI.LV
open Model MM
variable {K Ω : Type} [Field K] [DecidableEq K] {m n r r' a b t u : ℕ}

def budget (C d n r : ℕ) := C*n*r*root r*logR r^d

theorem log_pos (hr : 0 < r) : 1 ≤ logR r := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (2*r)
  change 2*r ≤ 2^logR r at h
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero (by omega : logR r ≤ 0), pow_zero] at h
  omega

theorem polylog_bound (hr : 0 < r) (k : ℕ) : logR r ^ k ≤ 4*k^k*r := by
  by_cases hz : k = 0
  · subst k; simp; omega
  have hp := Nat.pos_of_ne_zero hz
  have h0 (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have h1 : logR r ≤ k*(logR r / k + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (logR r) k
    have := Nat.mod_lt (logR r) hp
    omega
  calc
    _ ≤ (k * (2^(logR r / k)))^k :=
      Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ (h0 _))) _
    _ = k^k * 2^(logR r / k * k) := by rw [mul_pow,pow_mul]
    _ ≤ k^k * 2^logR r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.div_mul_le_self _ _))
    _ ≤ k^k * (2*(2*r)) := Nat.mul_le_mul_left _ (padded_side (by decide) (by omega))
    _ = _ := by ring

theorem budget_worst (hr : 0 < r) (C k n : ℕ) :
    budget C k n r ≤ 8*C*k^k*n*r^3 := by
  have hk : root r ≤ 2*r := by
    unfold root
    have := Nat.sqrt_le_self r
    omega
  calc
    _ ≤ C*n*r*(2*r)*(4*k^k*r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (polylog_bound hr k)
    _ = _ := by ring

theorem budget_ge (hn : 0 < n) (hr : 0 < r) (a b : ℕ) :
    1 ≤ n*r ∧ n*r ≤ n*r*root r*logR r^a ∧
    n*r*root r*logR r^a ≤ n*r*root r*logR r^(a+b) := by
  have h : 0 < root r := Nat.succ_pos _
  have h' := log_pos hr
  exact ⟨Nat.mul_pos hn hr,
    (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h')),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h' (by omega))⟩

theorem repeated (hn : 0 < n) (hr : 0 < r)
    (hm : m ≤ a*logR r^b) (ht : t ≤ budget u r' n r) :
    overhead (rounds m r) t + 24000*n*r ≤
      budget (24010 + 2*a*(2*u+26)) (r'+(b+1)) n r := by
  obtain ⟨h₁,h₂,h₃⟩ := budget_ge hn hr r' (b+1)
  let z := n*r*root r*logR r^r'
  have hz : 1 ≤ z := h₁.trans h₂
  have ht' : t ≤ u*z := ht.trans (by unfold budget z; exact le_of_eq (by ring))
  have hb : 2*t+26 ≤ (2*u+26)*z := by rw [add_mul,mul_assoc]; omega
  calc
    _ ≤ 24010*(n*r*root r*logR r^(r'+(b+1))) +
        (a*logR r^b*(2*logR r))*((2*u+26)*z) := by
      unfold overhead rounds
      rw [Nat.add_right_comm]
      exact Nat.add_le_add (by ring_nf at h₁ h₂ h₃ ⊢; omega)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) hb)
    _ = _ := by unfold budget z; rw [pow_add,pow_add]; ring

abbrev Instance (K : Type) [Field K] [DecidableEq K] (r n : ℕ) (Ω : Type) :=
  Program K (Input K r n) (Option (Output r n)) Ω

def cutoff (p : Instance K r n Ω) (m : ℕ) :=
  retry p (deterministic K r n) (rounds m r)

theorem cutoff_exact [Fintype Ω] (hn : 0 < n) (hr : 0 < r)
    {p : Instance K r n Ω} {x : Input K r n}
    (hc : Safe p x (Correct x)) (ht : Fast p x t) (hm : 0 < m) (hs : Success p x m) :
    (∀ w, ∃ ans time, (cutoff p m).run x w = (ans,time) ∧ Correct x ans ∧
        time ≤ overhead (rounds m r) t + 96000*n*r^3) ∧
    (cutoff p m).expect x ≤ (↑(overhead (rounds m r) t + 24000*n*r) : ℝ) := by
  have hq : Correct x ((deterministic K r n).run x).1 ∧
      ((deterministic K r n).run x).2 ≤ 96000*n*r^3 := by
    obtain ⟨ans,time,he,ha,ht'⟩ := deterministic_bound hn hr x
    rw [he]
    exact ⟨ha,ht'⟩
  exact total hc ht hq hm hs (by exact le_of_eq (by ring))

/-- Both inequalities refer to the same program, in particular the same
charge for random generation. The constants do not depend on the field. -/
def Meets [Fintype Ω] (p : Program K (Input K r n) (Output r n) Ω)
    (x : Input K r n) (C d D : ℕ) : Prop :=
  (∀ w, ∃ ans time, p.run x w = (ans,time) ∧ Correct x ans ∧ time ≤ D*n*r^3) ∧
    p.expect x ≤ (budget C d n r : ℝ)

def afterCost (a u : ℕ) := 24010 + 2*a*(2*u+26)
def afterWorst (C d : ℕ) := 96000+8*C*d^d

theorem combine [Fintype Ω] (hn : 0 < n) (hr : 0 < r)
    {p : Instance K r n Ω} {x : Input K r n}
    (hc : Safe p x (Correct x)) (ht : Fast p x (budget u r' n r))
    (hm : 0 < m) (hma : m ≤ a*logR r^b) (hs : Success p x m) :
    Meets (cutoff p m) x (afterCost a u) (r'+(b+1))
      (afterWorst (afterCost a u) (r'+(b+1))) := by
  obtain ⟨h,h'⟩ := cutoff_exact hn hr hc ht hm hs
  have hc' := repeated hn hr hma (le_refl (budget u r' n r))
  refine ⟨fun w => ?_,h'.trans (by exact_mod_cast hc')⟩
  obtain ⟨y,t,he,ha,hb⟩ := h w
  refine ⟨y,t,he,ha,hb.trans ?_⟩
  unfold afterWorst afterCost
  rw [add_mul,add_mul,Nat.add_comm]
  exact Nat.add_le_add_left ((Nat.le_add_right _ _).trans
    (hc'.trans (budget_worst hr _ _ _))) _

end WLMI.LV
end
