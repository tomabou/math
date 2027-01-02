import NR15.Shear.Batch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem hit_iff {e : ℤ × ℤ} {u : ℤ} : hit e u ↔ e.1 ≤ u ∧ u ≤ e.2 := by simp [hit]

theorem interval (a : t < len x) (h : i < size x) (jv : j < size x) (r : k < size x)
    (l : (batch (layout x)).2.1 t i) (u : (batch (layout x)).2.1 t j)
    (b : i ≤ k) (e : k ≤ j) : (batch (layout x)).2.1 t k := by
  rw [flag_in a h] at l
  rw [flag_in a jv] at u
  rw [flag_in a r,hit_iff]
  have mono := Merge.up (key x) (size x)
  exact ⟨(hit_iff.mp l).1.trans (mono i k (Nat.zero_le _) b r),
    (mono k j (Nat.zero_le _) e jv).trans (hit_iff.mp u).2⟩

theorem good (d : Ready x n c p) : Sweep.Good (batch (layout x)) n c p := by
  obtain ⟨q,v⟩ := d.prices
  refine ⟨⟨fun _ h _ a => support v h a,fun _ a _ h _ e _ b => interval a h e b⟩,
    d.pos,d.width,d.inner,d.horizontal,d.vertical,?_⟩
  intro i h
  refine le_trans (card_le_card ?_) (d.depth (key x (order x i)))
  intro t a
  obtain ⟨r,b⟩ := Windows.mem_group.mp a
  rw [flag_in (x:=x) r h] at b
  exact Windows.mem_group.mpr ⟨r,b⟩

theorem still (d : Regular x) (b : j < cols x) (i : ℕ) :
    step x (len x) i j = old x i j + dot (coef x) (table x) (len x) i j := by
  rw [telescoping (primary d) b i (Nat.zero_le _),dot,
      Fin.sum_univ_eq_sum_range (fun t => coef x i t * table x t j)]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases e : coef x i t = 0 <;> simp [live,e]

theorem untouched (d : Ready x n c p) (h : i < size x) (b : j < cols x)
    (e : prev x i (len x) = 0) :
    old x i j + Sweep.result (batch (layout x)) (inv x i) j = step x (len x) i j := by
  obtain ⟨v,w⟩ := back h
  rw [(good d).correct v b,still d.toRegular b i]
  congr 1
  change (∑ t : Fin (len x), (batch (layout x)).2.2.1 (inv x i) t.val * table x t.val j) = _
  apply sum_congr rfl
  intro t _
  rw [entry_in v t.isLt,w,ite_eq_left e]


end NR15.Shear
