import GMP.Queries.Stack.Scan

/-!
# Counting old cuts per channel

Sorting preserves the full multiset, including repeated thresholds.
A rank interval contains only entries of its own channel. We can
therefore reuse the unsorted count bound that also pays for scans.
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Mutations GMP.Reduction.ArrayCode
open Ordered (count rank value record total)
open Anchor (low high Threshold)
open Keys.Index (addr_read addr_limit)

variable {t : Ordered.Table} {f : ℕ → ℕ} {g : ℕ → Ordered.Pair}
  {n h a b c C L K : ℕ}

def freq (f : ℕ → ℕ) (n : ℕ) : Multiset ℕ := (List.range n).map f

theorem freq_succ (f : ℕ → ℕ) (n : ℕ) : freq f (n+1) = freq f n + {f n} := by
  simp [freq,List.range_succ,← Multiset.coe_add]

theorem lower (test : ∀ j < n, a ≤ j → j < b → f j = c) :
    min n b - a ≤ (freq f n).count c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun j hj => test j (by omega))
    rw [freq_succ,Multiset.count_add]
    by_cases e : a ≤ n ∧ n < b
    · rw [test n n.lt_succ_self e.1 e.2]
      simp only [Multiset.count_singleton,ite_true]
      omega
    · omega

theorem perm (v : Ordered.Stores t g n h) (q : Ordered.Pair → ℕ) :
    freq (fun j => q (record t j)) (count t) = freq (fun i => q (g i)) n := by
  let e := fun i => q (Ordered.item t.1.2 i)
  have list : (List.range (count t)).map (fun i => load t.2 i) = t.2.toList := by
    apply List.ext_getElem
    · simp [v.order.size]
    intro i ha hb
    have h : i < t.2.size := by simpa using hb
    simp only [List.getElem_map,List.getElem_range,Array.getElem_toList,load_eq h]
  have eq : (List.range n).map (fun i => q (g i)) = (List.range n).map e :=
    List.map_congr_left (fun i hi => by rw [← v.src i (List.mem_range.mp hi)])
  have k := v.order.perm.map e
  rw [v.size] at k
  change ((List.range (count t)).map (e ∘ fun i => load t.2 i) : Multiset ℕ) = _
  rw [← List.map_map,list]
  unfold freq
  rw [eq]
  exact Multiset.coe_eq_coe.mpr k

theorem count_zone (v : Ordered.Stores t g n h) (q : Ordered.Pair → ℕ)
    (pick : ∀ j < count t, a ≤ value t j → value t j < b → q (record t j) = c) :
    total t a b ≤ (freq (fun i => q (g i)) n).count c := by
  rw [← perm v q,total,← Nat.min_eq_right (v.bound b)]
  apply lower
  exact fun j hj l r => pick j hj
    (le_of_not_gt (fun e => l.not_gt ((v.lt hj).mpr e))) ((v.lt hj).mp r)

def packed (L : ℕ) (x : Threshold) : Ordered.Pair := (low L x.1+x.2,x.1)

theorem unique {u : ℕ} (hu : u < L) (l : low L c ≤ low L a+u)
    (r : low L a+u < high L c) : a = c := by
  exact (addr_read hu a).symm.trans
    (le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr r))
      ((Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr l))

theorem limited {s : ℕ → Threshold}
    (v : Ordered.Stores t (fun i => packed L (s i)) n h)
    (fit : ∀ i < n, (s i).2 < L)
    (f : ∀ c < C, (freq (fun i => (s i).1) n).count c ≤ K) :
    Anchor.History t L C K := by
  refine ⟨v.toValid,fun c hc => le_trans (count_zone v Prod.snd ?_) (f c hc)⟩
  intro j hj l r
  obtain ⟨i,hi,e⟩ := v.origin hj
  unfold value at l r
  rw [e] at l r ⊢
  exact unique (fit i hi) l r

end GMP.Queries.Supply
