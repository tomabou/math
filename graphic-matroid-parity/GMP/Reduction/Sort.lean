import GMP.Reduction.Runs

/-!
# Four stable endpoint passes and canonical duplicate removal

The sorting key uses four indices in Fin n. The running clock accounts for
one usability test per label, four counting passes, then one run scan.
-/

namespace GMP.Reduction

open Instance Finset

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- Ordered tuple of endpoint indices used by the passes. -/
def digits (p : Fin m) :=
  toLex ((G.key p).1.1,toLex ((G.key p).1.2,toLex ((G.key p).2.1,(G.key p).2.2)))

theorem digits_eq {p q : Fin m} : digits G p = digits G q ↔ G.key p = G.key q := by
  unfold digits
  generalize G.key p = u
  generalize G.key q = v
  rcases u with ⟨⟨a,b⟩,c,d⟩
  rcases v with ⟨⟨e,f⟩,g,h⟩
  simp [and_assoc]

/-- The stable sort leaves the original input label as the final tie break. -/
def sort (xs : List (Fin m)) : Counted (List (Fin m)) :=
  let w := Radix.pass (fun p => (G.key p).2.2) xs
  let x := Radix.pass (fun p => (G.key p).2.1) w.val
  let y := Radix.pass (fun p => (G.key p).1.2) x.val
  let z := Radix.pass (fun p => (G.key p).1.1) y.val
  ⟨z.val,w.clock+x.clock+y.clock+z.clock⟩

theorem sort_order {xs : List (Fin m)} (h : xs.Pairwise (· < ·)) :
    (sort G xs).val.Pairwise (Earlier (digits G)) := by
  have hw : (Radix.pass (fun p => (G.key p).2.2) xs).val.Pairwise
      (Earlier (fun p => (G.key p).2.2)) := Radix.pass_order _ h
  exact prepend (fun p => (G.key p).1.1) (prepend (fun p => (G.key p).1.2)
    (prepend (fun p => (G.key p).2.1) hw))

theorem sort_perm (xs : List (Fin m)) : (sort G xs).val.Perm xs := by
  exact (Radix.pass_perm _ _).trans ((Radix.pass_perm _ _).trans
    ((Radix.pass_perm _ _).trans (Radix.pass_perm _ _)))

theorem sort_clock (xs : List (Fin m)) : (sort G xs).clock = 8*(n + xs.length) := by
  have len (f : Fin m → Fin n) (l) := (Radix.pass_perm f l).length_eq
  simp only [sort,Radix.pass_clock,len]
  omega

def discard (xs : List (Fin m)) : List (Fin m) :=
  xs.filter fun p => decide (G.usable p)

/-- Original labels remaining after the four passes and adjacent comparison. -/
def keep : Counted (List (Fin m)) :=
  let xs := discard G (List.finRange m)
  let t := sort G xs
  let u := Runs.heads (digits G) t.val
  ⟨u.val,m+t.clock+u.clock⟩

theorem keep_bound : (keep G).clock ≤ 8*n + 10*m ∧ (keep G).val.length ≤ m := by
  let xs := discard G (List.finRange m)
  obtain ⟨c,l⟩ := Runs.size (digits G) (sort G xs).val
  rw [(sort_perm G xs).length_eq] at c l
  have d : xs.length ≤ m := by
    simpa [xs,discard] using List.length_filter_le (fun p => decide (G.usable p)) (List.finRange m)
  change m + (sort G xs).clock + (Runs.heads (digits G) (sort G xs).val).clock ≤ _ ∧ _
  rw [sort_clock,c]
  exact ⟨by omega,l.trans d⟩

/-- The executable scan retains exactly the least original label per usable key. -/
theorem mem_keep {p : Fin m} : p ∈ (keep G).val ↔ p ∈ G.retained := by
  let xs := discard G (List.finRange m)
  have hx : xs.Pairwise (· < ·) := (List.pairwise_lt_finRange m).filter _
  have hy (q) : q ∈ (sort G xs).val ↔ G.usable q := by
    rw [(sort_perm G xs).mem_iff]
    simp [xs,discard]
  change p ∈ (Runs.heads (digits G) (sort G xs).val).val ↔ _
  rw [Runs.mem _ _ (sort_order G hx),Runs.Minimal,G.mem_retained]
  simp only [hy,digits_eq]
  refine and_congr_right fun hp => ⟨?_,?_⟩
  · intro least
    have hr : G.usable (G.representative p) := by
      simpa only [usable,G.key_representative] using hp
    exact le_antisymm (G.representative_le p) (least _ hr (G.key_representative p))
  · intro eq q _ same
    rw [← eq, G.representative_eq_iff.mpr same.symm]
    exact G.representative_le q

end GMP.Reduction
