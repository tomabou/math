import WLMI.Scaling.LayerValue
import WLMI.Algebra.MatrixTheorem

/-! # Square-root phase bound and the harmonic charge for the pivots -/
noncomputable section
namespace WLMI.Layer
open Finset

def harmonic (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)⁻¹

theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  sum_nonneg (fun _ _ => by positivity)

theorem harmonic_mono {n m : ℕ} (h : n ≤ m) : harmonic n ≤ harmonic m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem harmonic_lower {n m : ℕ} (h : m ≤ n) :
    (n:ℝ) - m ≤ n * (harmonic n - harmonic m) := by
  have h' : ∑ i ∈ range n \ range m, ((i:ℝ)+1)⁻¹ = harmonic n - harmonic m := by
    rw [eq_sub_iff_add_eq]; exact sum_sdiff (range_mono h)
  rw [← h',mul_sum]
  calc
    _ = ∑ _i ∈ range n \ range m, (1:ℝ) := by
      rw [sum_const,card_sdiff_of_subset (range_mono h),card_range,card_range,nsmul_eq_mul,
        Nat.cast_sub h,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hn : i+1 ≤ n := mem_range.mp (mem_sdiff.mp hi).1
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hn

theorem harmonic_double (n : ℕ) (hn : 0 < n) :
    harmonic (2*n) ≤ harmonic n + 1 := by
  have h : n ≤ 2*n := by omega
  unfold harmonic
  rw [← sum_sdiff (range_mono h),add_comm _ (∑ i ∈ range n, ((i:ℝ)+1)⁻¹)]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ range (2*n) \ range n, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      have hx := Nat.le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
      exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
        (by exact_mod_cast (show n ≤ i+1 by omega)) |>.trans_eq (one_div _)
        |>.trans' (le_of_eq (one_div _).symm)
    _ = 1 := by
      rw [sum_const,card_sdiff_of_subset (range_mono h),card_range,card_range,
        show 2*n-n=n by omega,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem harmonic_log (n : ℕ) : harmonic n ≤ (Nat.clog 2 n : ℝ) + 1 := by
  have hp (k : ℕ) : harmonic (2^k) ≤ (k:ℝ) + 1 := by
    induction k with
    | zero => simp [harmonic]
    | succ k ih =>
      rw [pow_succ',Nat.cast_succ]
      exact (harmonic_double _ (pow_pos (by decide) _)).trans (by linarith)
  exact (harmonic_mono (Nat.le_pow_clog (by decide) n)).trans (hp _)

/-- The starting deficit f drops at every price adjustment. Before the
augmentation one has f times the cumulative distance at most U. -/
inductive Ledger (U : ℕ) : ℕ → ℝ → ℕ → ℝ → Prop
  | stop (f : ℕ) (t : ℝ) (h : f * t ≤ (U:ℝ)) : Ledger U f t 0 0
  | step {f g : ℕ} {t d c : ℝ} {k : ℕ} (h : g < f) (hd : 1 ≤ d)
      (hu : f * (t + d) ≤ (U:ℝ)) (tail : Ledger U g (t+d) k c) :
      Ledger U f t (k+1) (f*d+c)

variable {U f k : ℕ} {t c : ℝ}

theorem Ledger.length (h : Ledger U f t k c) : k ≤ f := by
  induction h with
  | stop => exact Nat.zero_le _
  | step hg _ _ _ ih => omega

theorem Ledger.mid (h : Ledger U f t k c) (ht : 0 ≤ t) {j : ℕ} (hj : j < k) :
    ((k-j:ℕ):ℝ) * (t+j+1) ≤ U := by
  induction h generalizing j with
  | stop => omega
  | @step f g t d c k hg hd hu tail ih =>
    cases j with
    | zero =>
      simp only [Nat.sub_zero,Nat.cast_zero,add_zero]
      apply le_trans _ hu
      have := tail.length
      gcongr; omega
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.cast_succ]
      apply le_trans _ (ih (by linarith) (by omega : j < k))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem Ledger.steps (h : Ledger U f t k c) (ht : 0 ≤ t) :
    k ≤ 2 * MM.root U := by
  by_contra! hk
  have hi := h.mid ht (show MM.root U < k by omega)
  have he : ((MM.root U:ℕ):ℝ)^2 ≤ U := by
    apply le_trans _ hi
    rw [sq]
    apply mul_le_mul (by exact_mod_cast (show MM.root U ≤ k - MM.root U by omega))
      (by linarith) (by positivity) (by positivity)
  have hz : MM.root U ^ 2 ≤ U := by exact_mod_cast he
  rw [sq] at hz
  exact (not_lt.mpr hz) (Nat.lt_succ_sqrt U)

theorem Ledger.charge (h : Ledger U f t k c) :
    c + f*t ≤ U * (harmonic f + 1) := by
  induction h with
  | stop f t hu => nlinarith [harmonic_nonneg f]
  | @step f g t d c k hg hd hu tail ih =>
    have hp : (0:ℝ) < f := by exact_mod_cast Nat.zero_lt_of_lt hg
    have hv := harmonic_lower hg.le
    have hn : (g:ℝ) ≤ f := by exact_mod_cast hg.le
    have hm : ((f:ℝ)-g)*(t+d) ≤ U * (harmonic f - harmonic g) := by
      apply le_of_mul_le_mul_left _ hp
      calc
        _ = ((f:ℝ)-g)*(f*(t+d)) := by ring
        _ ≤ ((f:ℝ)-g)*U := mul_le_mul_of_nonneg_left hu (by linarith)
        _ ≤ (f*(harmonic f - harmonic g))*U := mul_le_mul_of_nonneg_right hv (by positivity)
        _ = _ := by ring
    linarith

theorem Ledger.log_bound (h : Ledger U f 0 k c) {r : ℕ} (hf : f ≤ r) :
    c ≤ U * ((Nat.clog 2 r:ℝ) + 2) := by
  have h₁ := h.charge
  rw [mul_zero,add_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (by linarith [(harmonic_mono hf).trans (harmonic_log r)]) (by positivity))

end WLMI.Layer
end

/-! # A phase starts with a price adjustment and ends at a cut -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w z : Wt n} {s : Finset (Fin n)} {x' y' : Wt r} {u : Frame K r n}

abbrev Config (K : Type) (r n : ℕ) := Frame K r n × Wt n
abbrev Config.tab (v : Config K r n) := v.1.1
abbrev Config.X (v : Config K r n) := v.1.2.1.1
abbrev Config.Y (v : Config K r n) := v.1.2.1.2
abbrev Config.A (v : Config K r n) := v.1.2.2.1
abbrev Config.B (v : Config K r n) := v.1.2.2.2.1
abbrev Config.C (v : Config K r n) := v.1.2.2.2.2

structure Ordered (D F : Tab K r n) (w : Wt n) (v : Config K r n) : Prop where
  closed : Closed D F v.2 (dualR w v.2) (top r n) v.1
  gx : Grid v.X
  gy : Grid v.Y
  gp : Grid v.2

variable {v v' : Config K r n}

theorem Ordered.feasible (h : Ordered D F w v) :
    Feasible v.tab w v.X v.Y := by simpa only [dualR_weight] using h.closed.good.feasible

theorem Ordered.blocked (h : Ordered D F w v) :
    Blocked v.tab w v.X v.Y := by simpa only [dualR_weight] using h.closed.blocked

theorem Ordered.opt (h : Ordered D F w v) (hf : defect v.tab = 0) :
    Basis D F (picked v.tab.1.2) ∧ ∀ t, Basis D F t →
      wt w t ≤ wt w (picked v.tab.1.2) + (t \ picked v.tab.1.2).card := by
  simpa only [dualR_weight] using full_approx h.closed.valid h.closed.good hf

theorem ground (hp : Good S x y a b c p (dualR w p) T) (hv : Valid D F S)
    (hc : Common D F s) (hs : s.card = r) :
    wt w s - ((s \ picked S.1.2).card:ℝ) ≤ value x y := by
  simpa only [dualR_weight] using lower hp hv hc hs

theorem block_grid (h : Start D F p (dualR w p) T u)
    (hw : Grid w) (hp : Grid p) (hy : Grid u.2.1.2) :
    Grid (block T p (dualR w p) u).2.1.2 := by
  obtain ⟨hc,_,ht⟩ := h.complete
  let z := block T p (dualR w p) u
  intro j
  cases hj : z.1.2.2 j with
  | none =>
    obtain ⟨_,_,hu⟩ := ht.right
    rw [(hu j hj).1.2]
    exact hy _
  | some f =>
    obtain ⟨i,hi⟩ := hc.valid.back hj
    rw [(hc.good.pair (i := i) (j := j) (e := f) ⟨hi,hj⟩).2.1]
    exact (((hw f).sub (hp f)).sub whole_one).add whole_one

variable [DecidableEq K] {t m : ℕ}
  (H : Fast.TreeCost K (Fin r) r t m)

/-- Expose the pre-augmentation instance; it is here that the price
estimate is sharp, before any unit increases on entering labels. -/
def openPhase (w : Wt n) (v : Config K r n) : Config K r n :=
  let xy := adjust H v.tab w v.X v.Y
  let p' := reprice v.tab.1.1 xy.1 v.2
  (restart v.tab v.X v.Y v.A v.B v.C v.2 xy.1 xy.2 p',p')

def closePhase (w : Wt n) (u : Config K r n) : Config K r n :=
  (block (top r n) u.2 (dualR w u.2) u.1,u.2)

def cycle (w : Wt n) (v : Config K r n) := closePhase w (openPhase H w v)
def changes (w : Wt n) (v : Config K r n) :=
  let u := openPhase H w v
  count (top r n) u.2 (dualR w u.2) u.1

structure Joint (D F : Tab K r n) (w : Wt n) (v u v' : Config K r n) (k : ℕ) (δ : ℝ) :
    Prop where
  dist : 1 ≤ δ
  repr : u.tab = v.tab
  shift : Shift v.tab v.X v.Y u.X u.Y δ
  good : Good u.tab u.X u.Y u.A u.B u.C u.2 (dualR w u.2) (top r n)
  done : Ordered D F w v'
  first : v'.X = u.X
  swap : Transfer v.tab u.Y v'.tab v'.Y k
  progress : defect v'.tab < defect v.tab

theorem cycle_ok (h : Ordered D F w v) (hw : Grid w) (hc : Common D F s)
    (hs : s.card = r) (hf : 0 < defect v.tab) :
    ∃ δ, Joint D F w v (openPhase H w v) (cycle H w v) (changes H w v) δ := by
  let u := openPhase H w v
  obtain ⟨δ,hg⟩ := adjust_ok H h.closed.valid h.feasible hw h.gx h.gy hc hs hf
  change Raised v.tab w v.X v.Y u.X u.Y δ at hg
  have hp : Grid u.2 := reprice_grid hg.ints.1 h.gp _
  have hstart : Start D F u.2 (dualR w u.2) (top r n) u.1 := by
    have hg' : Raised v.tab (weight v.2 (dualR w v.2)) v.X v.Y u.X u.Y δ := by
      rw [dualR_weight]; exact hg
    have h' := restart_ok h.closed.valid h.closed.good hg'
    rw [dualR_weight] at h'
    exact h'
  have hpath : ¬ Blocked u.tab (weight u.2 (dualR w u.2)) u.X u.Y := by
    rw [dualR_weight]; exact hg.path
  obtain ⟨hq,hx,ht⟩ := hstart.complete
  have hi := hstart.progress hpath
  refine ⟨δ,hg.positive h.blocked,rfl,hg.shift,hstart.good,
    ⟨hq,?_,block_grid hstart hw hp hg.ints.2,hp⟩,hx,ht,?_⟩
  · change Grid (block (top r n) u.2 (dualR w u.2) u.1).2.1.1
    rw [hx]; exact hg.ints.1
  · change defect (block (top r n) u.2 (dualR w u.2) u.1).1 < defect u.1.1
    change 0 < defect u.1.1 at hf
    unfold defect at *
    omega

end WLMI.Layer
end

/-! # Charging price shifts to the initial gap, before the succeeding pivots -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w z : Wt n} {s : Finset (Fin n)} {δ μ : ℝ} {k U : ℕ} {v u v' v₀ : Config K r n}

/-- The witness s need not be optimal. The bound below must apply to
every possible intermediate common set, including the initial one. -/
structure Budget (D F : Tab K r n) (w z : Wt n) (v₀ : Config K r n)
    (s : Finset (Fin n)) (U : ℕ) : Prop where
  initial : Ordered D F w v₀
  integral : Grid w
  common : Common D F s
  full : s.card = r
  major : Majorant v₀.tab.1.1 v₀.tab.2.1 w v₀.X v₀.Y z
  near : ∀ t, Common D F t → r - t.card ≤ defect v₀.tab →
    value v₀.X v₀.Y - wt w s + ((s \ t).card:ℝ) ≤ (U:ℝ)

structure At (D F : Tab K r n) (w : Wt n) (v₀ v : Config K r n) (δ : ℝ) : Prop where
  ordered : Ordered D F w v
  nn : 0 ≤ δ
  anch : Anchor v₀.tab.1.1 v₀.tab.2.1 v₀.X v₀.Y v.tab v.X v.Y δ
  few : defect v.tab ≤ defect v₀.tab

theorem Budget.beginAt (g : Budget D F w z v₀ s U) : At D F w v₀ v₀ 0 :=
  ⟨g.initial,le_rfl,anchored _ _ _,le_rfl⟩

theorem At.next (h : At D F w v₀ v δ) (g : Joint D F w v u v' k μ) :
    At D F w v₀ v' (δ+μ) := by
  refine ⟨g.done,by linarith [h.nn,g.dist],?_,g.progress.le.trans h.few⟩
  rw [g.first]
  exact h.anch.next g.shift g.swap

theorem At.envelope (h : At D F w v₀ v δ) (g : Budget D F w z v₀ s U) :
    value v.X v.Y ≤ value v₀.X v₀.Y - defect v.tab * δ :=
  h.anch.main g.major h.ordered.closed.valid h.ordered.feasible

theorem At.bound (h : At D F w v₀ v δ) (g : Budget D F w z v₀ s U) :
    defect v.tab * δ ≤ (U:ℝ) := by
  have hv : Valid D F v.tab := h.ordered.closed.valid
  have ha : wt w s - ((s \ picked v.tab.1.2).card:ℝ) ≤ value v.X v.Y :=
    ground h.ordered.closed.good hv g.common g.full
  linarith [h.envelope g,g.near _ hv.common h.few]

theorem At.debit (h : At D F w v₀ v δ) (g : Budget D F w z v₀ s U)
    (j : Joint D F w v u v' k μ) :
    defect v.tab * (δ+μ) ≤ (U:ℝ) := by
  have hv : Valid D F v.tab := h.ordered.closed.valid
  have hv' : Valid D F u.tab := by rw [j.repr]; exact hv
  have ha : wt w s - ((s \ picked u.tab.1.2).card:ℝ) ≤ value u.X u.Y :=
    ground j.good hv' g.common g.full
  rw [j.repr,j.shift.cost hv] at ha
  linarith [h.envelope g,g.near _ hv.common h.few]

theorem Joint.balance (j : Joint D F w v u v' k μ) (hv : Valid D F v.tab) :
    value v'.X v'.Y = value v.X v.Y - defect v.tab * μ + k := by
  rw [← j.shift.cost hv,value,value,j.first,j.swap.price,add_assoc]

end WLMI.Layer
end

/-! # Correctness and operation counts of a price-refinement pass -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w z : Wt n} {s : Finset (Fin n)} {δ : ℝ} {U : ℕ} {v v₀ : Config K r n}
  [DecidableEq K] {t m : ℕ} (H : Fast.TreeCost K (Fin r) r t m)

def step (w : Wt n) (v : Config K r n) : Config K r n ⊕ Config K r n :=
  if defect v.tab = 0 then .inr v else .inl (cycle H w v)

/-- Auxiliary quantities about the *same* bounded iteration. They are
not computations that the program needs to perform. -/
def counts (w : Wt n) : ℕ → Config K r n → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, v =>
    if defect v.tab = 0 then (0,0) else
      let q := counts w k (cycle H w v)
      (q.1+1,changes H w v + q.2)

theorem run (g : Budget D F w z v₀ s U) (h : At D F w v₀ v δ)
    {fuel : ℕ} (hf : defect v.tab < fuel) :
    ∃ u c, loop (step H w) fuel v = some u ∧ Ordered D F w u ∧ defect u.tab = 0 ∧
      value u.X u.Y ≤ value v₀.X v₀.Y ∧
      Ledger U (defect v.tab) δ (counts H w fuel v).1 c ∧
      value u.X u.Y = value v.X v.Y - c + (counts H w fuel v).2 := by
  induction fuel generalizing v δ with
  | zero => omega
  | succ l ih =>
    rw [loop,step,counts]
    by_cases he : defect v.tab = 0
    · simp only [he,ite_true,Nat.cast_zero]
      have htop := h.envelope g
      rw [he,Nat.cast_zero,zero_mul,sub_zero] at htop
      exact ⟨v,0,rfl,h.ordered,he,htop,Ledger.stop _ _ (by simpa only [he] using h.bound g),by ring⟩
    simp only [ite_eq_right he]
    obtain ⟨μ,hj⟩ := cycle_ok H h.ordered g.integral g.common g.full (Nat.pos_of_ne_zero he)
    obtain ⟨u,c,hl,ho,hu,hv,ha,hc⟩ := ih (h.next hj) (by have := hj.progress; omega)
    refine ⟨u,_,hl,ho,hu,hv,.step hj.progress hj.dist (h.debit g hj) ha,?_⟩
    rw [hc,hj.balance h.ordered.closed.valid,Nat.cast_add]
    ring

def finish (w : Wt n) (v : Config K r n) :=
  (loop (step H w) (r+1) v).getD v

def passCount (w : Wt n) (v : Config K r n) := (counts H w (r+1) v).1
def pivotCount (w : Wt n) (v : Config K r n) := (counts H w (r+1) v).2

/-- At most 2(sqrt U + 1) distance adjustments and
U (ceil(log₂ f) + 2) paired pivots, with f the initial deficit. -/
theorem digit (g : Budget D F w z v₀ s U) :
    let u := finish H w v₀
    Ordered D F w u ∧ defect u.tab = 0 ∧ Basis D F (picked u.tab.1.2) ∧
    (∀ s', Basis D F s' → wt w s' ≤ wt w (picked u.tab.1.2) + (s' \ picked u.tab.1.2).card) ∧
    passCount H w v₀ ≤ 2 * MM.root U ∧
    pivotCount H w v₀ ≤ U * (Nat.clog 2 (defect v₀.tab)+2) := by
  obtain ⟨u,c,hl,ho,hu,hv,ha,hc⟩ := run H g g.beginAt (fuel := r+1) (by unfold defect; omega)
  simp only [finish,hl,Option.getD_some]
  obtain ⟨hb,he⟩ := ho.opt hu
  refine ⟨ho,hu,hb,he,ha.steps le_rfl,?_⟩
  have h₁ : ((counts H w (r+1) v₀).2:ℝ) ≤ c := by linarith
  have h₂ := h₁.trans (ha.log_bound le_rfl)
  exact_mod_cast h₂

end WLMI.Layer
end
