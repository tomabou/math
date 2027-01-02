import NR15.Tier.Events

/-! Cost of insertion scheduling and of materializing both temporal maps. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR53.Doubling NR15.Tier.Stream Finset

variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {T : I → ℝ}

theorem paid_times (w : I → Mem Link) (n : I → ℕ) (p : ∀ u, 0 < n u) :
    Paid F (fun u => (w u,n u)) (fun u => times (w u) (n u))
      (fun u => (n u:ℝ)*n u) := by
  have q := Budget.of_nat p
  have h : Budget (fun u => (n u:ℝ)*n u) :=
    fun u => one_le_mul_of_one_le_of_one_le (q u) (q u)
  apply Paid.loop (n := n) (s := fun u => times (w u)) h q 1 (by simp)
    Paid.input.snd ((Fixed.num 0).empty.paid _ h)
  let y := fun j : Tick n => (((w j.1,n j.1),j.2.val),times (w j.1) j.2.val)
  let g : Budget (fun j : Tick n => (n j.1:ℝ)) := fun j => q j.1
  let arg : Type := ((Mem Link × ℕ) × ℕ) × Mem ℕ
  have a : Fixed F (fun z : arg => z.1.2+1) := by circuit
  have b : Fixed F (fun z : arg × ℕ =>
      let i := z.1.1.2
      let v := z.1.1.1.1 i
      let r := if i = 0 then 0 else z.1.2 v.2
      if z.2 = i then r+(v.1+1) else shifted z.1.2 r v.1 z.2) := by circuit
  exact Fixed.payTab a (Fixed.num 0) b y g (fun j => Nat.cast_le.mpr j.2.isLt)

theorem paid_event (m : I → Mem ℕ) (n : I → ℕ)
    (h : Budget T) (le : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (m i,n i)) (fun i => event (m i) (n i)) T :=
  paid_scan Fixed.right (Fixed.num 0).empty
    (show Fixed F (fun z : ((Mem ℕ × ℕ) × ℕ) × Mem ℕ =>
      store z.2 (z.1.1.1 z.1.2) (z.1.2+1)) by circuit) _ h le

def pathCost (w : Mem Link) (n : ℕ) :=
  NR53.scan 0 (fun j r => r + 2*((w j).1+1)) n

theorem path_eq (a : Grid Bool) (n b : ℕ) :
    pathCost (links a n b) n = length a b n := by
  suffices g : ∀ k, k ≤ n → pathCost (links a n b) k = length a b k from g _ le_rfl
  intro k
  induction k with
  | zero => simp [pathCost,NR53.scan,length]
  | succ k ih =>
    intro h
    have p : k < n := h
    change pathCost _ k + 2*((links a n b k).1+1) = _
    rw [ih p.le,length,length,sum_range_succ,links,tab_in _ _ p,link_dist p]

theorem paid_path (w : I → Mem Link) (n : I → ℕ)
    (h : Budget T) (le : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (w i,n i)) (fun i => pathCost (w i) (n i)) T :=
  paid_scan Fixed.right (Fixed.num 0)
    (show Fixed F (fun z : ((Mem Link × ℕ) × ℕ) × ℕ =>
      z.2+2*((z.1.1.1 z.1.2).1+1)) by circuit) _ h le

def climb (m : ℕ) (k : ℕ) :=
  NR53.scan (0,1) (fun _ (s : ℕ × ℕ) => if s.2 ≤ m then (s.1+1,s.2*2) else s) k

theorem climb_eq {m : ℕ} (p : 0 < m) (k : ℕ) :
    climb m k = (min k (stop m),2^min k (stop m)) := by
  induction k with
  | zero => simp [climb,NR53.scan]
  | succ k ih =>
    rw [climb,NR53.scan]
    change (if (climb m k).2 ≤ m then ((climb m k).1+1,(climb m k).2*2) else climb m k) = _
    rw [ih]
    by_cases h : k < stop m
    · simp only [min_eq_left h.le,min_eq_left (show k+1 ≤ stop m from h),
        ite_eq_left ((holds p).mpr h),pow_succ]
    · have u : stop m ≤ k := by omega
      simp only [min_eq_right u,min_eq_right (show stop m ≤ k+1 by omega),
        ite_eq_right (not_le.mpr (show m < 2^stop m from outside m))]

theorem paid_horizon (m : I → ℕ) (p : ∀ i, 0 < m i) (h : Budget T)
    (le : ∀ i, (m i:ℝ)+1 ≤ T i) :
    Paid F m (fun i => (stop (m i),ceiling (m i))) T := by
  have g : Paid F m (fun i => climb (m i) (m i+1)) T :=
    paid_scan (Fixed.var.inc (Fixed.num 1)) ((Fixed.num 0).pair (Fixed.num 1))
      (show Fixed F (fun z : (ℕ × ℕ) × ℕ × ℕ =>
        if z.2.2 ≤ z.1.1 then (z.2.1+1,z.2.2*2) else z.2) by circuit)
      _ h (by simpa using le)
  exact g.congr (fun i => by rw [climb_eq (p i),min_eq_right (show stop (m i) ≤ m i+1 from
      Nat.succ_le_succ (Nat.log_le_self _ _))]; rfl)

end NR15.Tier.Compare
