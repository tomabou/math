import NR15.Root.Develop

/-! Frontier demands of a compressed interior component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}

def Rest (e : I → ℕ) (T : Finset I) (q : Mem Cell) :=
  ∀ i, q (e i) = (decide (i ∈ T),0,Stack.zero)
def append (q : Mem Cell) (k w : ℕ) :=
  store q k ((q k).1,(q k).2.1,Stack.push (q k).2.2 w)
def notify (m : Mem Bool) (r : Mem ℕ) (v : ℕ × ℕ) (q : Mem Cell) :=
  if m v.2 then append q (r v.2) v.1 else q
def batch (m : Mem Bool) (r : Mem ℕ) (z : Spool) (q : Mem Cell) :=
  scan q (fun i w => notify m r (z.2 i) w)
def queued (m : Mem Bool) (r : Mem ℕ) (z : Spool) (q : Mem Cell) := batch m r z q z.1

theorem support_push (x : Stack) (u : ℕ) :
    support (x.push u) = insert u (support x) := by
  have h : Stack.Names id x (support x) := by simp [Stack.Names,support]
  simpa [Stack.Names,support] using h.push u

theorem packed (k j : ℕ) :
    j ∈ support (batch m r z q n k).2.2 ↔
    j ∈ support (q k).2.2 ∨ ∃ v, (j,v) ∈ (range n).image z.2 ∧ m v = true ∧ r v = k := by
  induction n with
  | zero => simp [batch,scan]
  | succ n ih =>
    rw [show batch m r z q (n+1) = notify m r (z.2 n) (batch m r z q n) from rfl]
    rw [range_add_one,image_insert]
    by_cases t : m (z.2 n).2 = true
    · rw [notify,ite_eq_left t,append]
      by_cases v : k = r (z.2 n).2
      · rw [v,store_same]
        simp only [support_push,mem_insert,← v,ih]
        grind
      rw [store_other _ _ v,ih]
      grind
    rw [notify,ite_eq_right t,ih]
    grind

theorem names_pending (d : Bound E A e z) (h : Flag e (core E A) m)
    (g : Function.Injective e) (p : Rest e (core E A) q) (i : I) :
    Stack.Names e (queued m r z q (e i)).2.2 (pending E A e r (e i)) := by
  change support _ = _
  ext j
  rw [queued,packed,p]
  simp only [Stack.zero,support,range_zero,image_empty,notMem_empty,false_or]
  constructor
  · rintro ⟨v,u,t,y⟩
    obtain ⟨l,a,j',b,k⟩ := Spool.mem_edgeSet.mp (d ▸ u : (j,v) ∈ Spool.edgeSet e E (rim E A))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact mem_image_of_mem _ (mem_filter.mpr ⟨a,j',mem_fib.mpr y,(h _).mp t,b⟩)
  intro b
  obtain ⟨l,a,rfl⟩ := mem_image.mp b
  obtain ⟨w,j,c,t,y⟩ := mem_filter.mp a
  exact ⟨_,(d.symm ▸ Spool.mem_edgeSet.mpr ⟨_,w,_,y,rfl⟩ : (e l,e j) ∈ z.ends),(h _).mpr t,mem_fib.mp c⟩

theorem flags (k : ℕ) : (batch m r z q n k).1 = (q k).1 ∧
    (batch m r z q n k).2.1 = (q k).2.1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show batch m r z q (n+1) = notify m r (z.2 n) (batch m r z q n) from rfl]
    unfold notify append
    split
    · by_cases h : k = r (z.2 n).2
      · rwa [h,store_same,← h]
      rwa [store_other _ _ h]
    exact ih

theorem lengths (p : Rest e T q) :
    ∑ k ∈ names e, (batch m r z q n k).2.2.1 ≤ n := by
  induction n with
  | zero =>
    exact le_of_eq (sum_eq_zero (fun k h => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      change (q (e i)).2.2.1 = 0
      rw [p]; rfl))
  | succ n ih =>
    rw [show batch m r z q (n+1) = notify m r (z.2 n) (batch m r z q n) from rfl]
    let k := r (z.2 n).2
    let f := batch m r z q n
    let g := notify m r (z.2 n) f
    have h (l) (y : l ≠ k) : g l = f l := by
      unfold g notify append
      split
      · exact store_other _ _ y
      rfl
    have a : (g k).2.2.1 ≤ (f k).2.2.1+1 := by
      unfold g notify append
      split
      · rw [show k = r (z.2 n).2 from rfl,store_same]; exact le_rfl
      exact Nat.le_succ _
    change (∑ l ∈ names e, (g l).2.2.1) ≤ _
    by_cases v : k ∈ names e
    · have t : (∑ l ∈ (names e).erase k, (g l).2.2.1) =
          ∑ l ∈ (names e).erase k, (f l).2.2.1 :=
        sum_congr rfl fun l y => by rw [h l (mem_erase.mp y).1]
      rw [← sum_erase_add _ _ v,t]
      change (∑ l ∈ names e, (f l).2.2.1) ≤ n at ih
      rw [← sum_erase_add _ _ v] at ih
      omega
    exact le_trans (sum_le_sum (fun l t => by
      rw [h l (by rintro rfl; contradiction)])) (ih.trans (Nat.le_succ _))

end NR15.Root.DNS.Layers
