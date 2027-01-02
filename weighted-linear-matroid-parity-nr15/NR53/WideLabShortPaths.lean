import NR53.GroveRun

/-! Estimate actual chain lengths by per-axis incidence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Nested.Grove
open Finset
variable {w : Grove} {r t i j k m d n : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Grove}
variable {s : ℝ} {z : ι → Request F}

def visits (w : Grove) (i : ℕ) := (range w.count).filter fun j => i ∈ w.area j

def Low (w : Grove) (d : ℕ) := ∀ i < w.width, (visits w i).card ≤ d

theorem Low.volume (g : Low w d) :
    (∑ j ∈ range w.count, (w.area j).card) ≤ w.width*d := by
  calc
    _ = ∑ i ∈ range w.width, (visits w i).card := by
      simp only [area,visits,mem_filter,mem_range]
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i a
      simp only [mem_range.mp a,true_and]
    _ ≤ ∑ _i ∈ range w.width, d := sum_le_sum fun i p => g i (mem_range.mp p)
    _ = _ := by simp

theorem Low.path (g : Low w d) (h : w.Sound) (k : ℕ) :
    (w.chain k).len ≤ d := by
  by_cases a : 0 < (w.chain k).len
  · let j := (w.chain k).slot 0
    have e := is_slot a
    have m := h.has j e.1
    have t := (g (w.pin j) (mem_range.mp (mem_filter.mp m).1))
    rw [← card_range (w.chain k).len]
    refine le_trans ?_ t
    apply card_le_card_of_injOn (w.chain k).slot
    · intro u b
      obtain ⟨p,q⟩ := is_slot (mem_range.mp b)
      exact mem_filter.mpr ⟨mem_range.mpr p,
        h.inside e.1 p (e.2.trans q.symm) (along (Nat.zero_le _) (mem_range.mp b)) m⟩
    exact fun _ a _ b => (enumerate_spec (fun i => decide (w.tops i = k)) w.count).inject _
      (mem_range.mp a) _ (mem_range.mp b)
  omega

/-! Charge the actual sum of all odd-kernel calls. -/
section

def quote (s : ℝ) (w : Grove) := w.overhead + ∑ i ∈ range w.roots.1, w.item s i

theorem quote_overhead (s : ℝ) (w : Grove) : w.overhead ≤ quote s w :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => zero_le_one.trans (enough_item _ _ _)))

theorem quote_total (s : ℝ) (w : Grove) :
    (∑ i ∈ range w.roots.1, w.item s i) ≤ quote s w :=
  le_add_of_nonneg_left (by unfold overhead;positivity)

omit [Field F] [DecidableEq F] in
theorem scan_budget (z : ι → Request F) : Budget (fun i => (z i).1.quote s) :=
  fun i => (enough (fun i => (z i).1) i).trans (quote_overhead s _)

theorem scan_payment (z : ι → Request F) :
    Paid F z (fun i => load (z i)) (fun i => (z i).1.quote s) := by
  let x := fun i => (z i).1
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => (z i).1.quote s)
  exact v.pair (v.fst.seq (((paid_tops x).pair (paid_roots x)).mono
    (fun _ => quote_overhead s _)))

set_option maxHeartbeats 1100000 in
theorem scan_loop (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
   (z : ι → Request F) :
    Paid F (fun i => load (z i)) (fun i => built (z i)) (fun i => (z i).1.quote s) := by
  let n := fun i => (z i).1.roots.1
  let h := fun i => (z i).1.logbook (z i).2.1 (z i).2.2
  let U := fun i t => (z i).1.item s t
  let T := fun i => (z i).1.quote s
  let E := Mem (Value F)
  let x := fun i => load (z i)
  have b := scan_budget (s:=s) z
  have a := Fixed.var (F:=F) (X:=Loaded F)
  refine Paid.amortized (n:=n) (s:=h) (U:=U) b (fun _ _ _ => enough_item _ _ _) 1
    (fun i => by simpa using (quote_total s (z i).1)) (a.snd.snd.fst.paid x b)
    ((((Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty).empty).paid x b) ?_
  let y := fun j : Tick n => ((x j.1,j.2.val),h j.1 j.2.val)
  have c : Budget (fun j : Tick n => U j.1 j.2.val) := fun _ => enough_item _ _ _
  have u := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1 j.2.val)
  have v := u.fst.seq (paid_piece P hs (fun j : Tick n => z j.1)
    (fun j => j.2.val) (fun j => j.2.isLt))
  have k := Fixed.var (F:=F) (X:=((Loaded F × ℕ) × E) × Value F)
  exact (u.pair v).thenFixed
    (k.fst.snd.put (k.fst.fst.fst.snd.snd.snd.get k.fst.fst.snd) k.snd) c

theorem scan_paid (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
   (z : ι → Request F) :
    Paid F z (fun i => solve (z i)) (fun i => (z i).1.quote s) := by
  let X := Loaded F × Mem (Value F)
  have a := Fixed.var (F:=F) (X:=X)
  have p := Fixed.var (F:=F) (X:=X × ℕ)
  have u := p.fst.snd.get (p.fst.fst.snd.fst.get p.snd)
  have d := scan_payment (s:=s) z
  exact (d.pair (d.seq (scan_loop P hs z))).seq
    (a.fst.fst.fst.fst.fst.payTab (Fixed.lit 0).empty
      (u.snd.get ((u.fst.get p.snd).dec (.num 1))) _ (scan_budget (s:=s) z)
      (fun i => (le_add_of_nonneg_right zero_le_one).trans
        (((z i).1.floor).trans (quote_overhead s _))))

end

/-! Laminar odd-kernel computation under a maximum per-axis height. -/
def unitCharge (s : ℝ) (w : Grove) (d : ℕ) :=
  ((w.live.card+2*d+1:ℕ):ℝ)^(s-2)*w.breadth

theorem unitCharge_lower (hs : 2 ≤ s) (w : Grove) (d : ℕ) :
    (w.breadth:ℝ) ≤ w.unitCharge s d :=
  le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (sub_nonneg.mpr hs))

theorem Low.product (g : Low w d) (h : w.Sound) (hs : 2 ≤ s) :
    (∑ t ∈ range w.roots.1, WideChoice.tariff s (w.piece t).d (w.piece t).size) ≤
      w.mass * ((logFactor w.width:ℝ)+1) * w.unitCharge s d := by
  calc
    _ ≤ ∑ t ∈ range w.roots.1, ((w.piece t).d:ℝ)*w.unitCharge s d := by
      apply sum_le_sum
      intro t _
      have a : (w.shared t).card ≤ w.live.card := card_filter_le _ _
      have b : (w.piece t).len ≤ d := g.path h _
      have p : (w.piece t).d ≤ w.live.card+2*d+1 := by have := h.degree t;omega
      refine (WideChoice.per_row hs p (Nat.le_of_succ_le (w.flat t))).trans ?_
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degrees)
        (by unfold unitCharge;positivity)

theorem Low.total (g : Low w d) (h : w.Sound) (hs : 2 ≤ s) :
    w.quote s ≤ 4*(w.mass * ((logFactor w.width:ℝ)+1) * w.unitCharge s d) := by
  have a : w.overhead ≤ (w.mass:ℝ)*w.breadth := by
    unfold overhead
    gcongr
    · exact_mod_cast (by unfold mass;omega : w.count+1 ≤ w.mass)
    · exact_mod_cast (by unfold breadth;omega : w.width+w.count+1 ≤ w.breadth)
  have b : (w.mass:ℝ)*w.breadth ≤ w.mass * ((logFactor w.width:ℝ)+1) * w.unitCharge s d :=
    mul_le_mul (le_mul_of_one_le_right (by positivity) (by simp)) (unitCharge_lower hs w d)
      (by positivity) (by positivity)
  have u : (w.roots.1:ℝ)*(w.count+1) ≤ w.overhead := by
    unfold overhead
    gcongr
    · exact (Nat.cast_le.mpr (w.roots_le)).trans (le_add_of_nonneg_right zero_le_one)
    · linarith [show (0:ℝ) ≤ w.width by positivity]
  simp only [quote,item,Strip.fee,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [u,a,b,w.charges,g.product h hs]

end NR53.Nested.Grove
