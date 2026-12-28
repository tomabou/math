import GMP.Near.Sample.Registry

/-!
# Exact coverage of every sampled leaf and every retained fork
-/

namespace GMP.Near.Sample

open GMP.Cluster

variable {s : Store} {t a : Tape} {R N K H G r i j u v : ℕ}

theorem Ledger.root (h : Ledger s t R N K H G a) (hr : r < R) :
    item a (r+1) = (r,K) := by rw [h.slots.root hr,h.tree.top]

theorem Ledger.recorded (h : Ledger s t R N K H G a) (live : Live a u) :
    Recorded s t R N K G u (owner a u) (idAt a u) := by
  have size := live.bound
  rw [h.slots.size,Sample.slots] at size
  have ne : u ≠ 0 := by
    rintro rfl
    exact live (congrArg Prod.snd h.slots.null)
  by_cases small : u ≤ R
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have hr : r < R := small
    unfold owner idAt
    rw [h.root hr]
    exact ⟨hr,chosen_root h.tree t G r,by simp [Origin]⟩
  let j := (u-R-1)/2
  have valid : j < count t.size G := by unfold j; omega
  have which : u = leaves R j ∨ u = forks R j := by unfold leaves forks j; omega
  rcases which with eq | eq
  · rw [eq] at live ⊢
    exact h.leaf valid live
  rw [eq] at live ⊢
  exact h.fork valid live

theorem Ledger.injective (h : Ledger s t R N K H G a) (vi : Valid K i)
    (p : Origin s t R N K G u r i) (q : Origin s t R N K G v r i) : u = v := by
  unfold Origin at p q
  by_cases top : i = K
  · rw [ite_eq_left top] at p q
    exact p.trans q.symm
  rw [ite_eq_right top] at p q
  by_cases leaf : i ≤ N
  · rw [ite_eq_left leaf] at p q
    obtain ⟨j,rfl,hj,eq⟩ := p
    obtain ⟨k,rfl,hk,eq'⟩ := q
    rw [hj.unique hk h.order h.pos (eq.trans eq'.symm)]
  rw [ite_eq_right leaf] at p q
  obtain ⟨j,rfl,hj⟩ := p
  obtain ⟨k,rfl,hk⟩ := q
  rw [hj.unique hk h.order h.pos h.tree vi (lt_of_not_ge leaf)]

theorem Ledger.registry (h : Ledger s t R N K H G a) : Registry s R N K H a where
  tree := h.tree
  null := h.slots.null
  valid := fun live => ⟨(h.recorded live).1,(h.recorded live).2.1.1⟩
  root := fun _ => h.root
  unique := by
    intro u v hu hv r i
    have q := (h.recorded hv).2.2
    rw [← r,← i] at q
    exact h.injective (h.recorded hu).2.1.1 (h.recorded hu).2.2 q

theorem Ledger.covers (h : Ledger s t R N K H G a) (hr : r < R)
    (keep : Chosen s t N K G r i) : ∃ u, Live a u ∧ owner a u = r ∧ idAt a u = i := by
  suffices ∃ u, item a u = (r,i) by
    obtain ⟨u,eq⟩ := this
    unfold Live owner idAt
    refine ⟨u,?_⟩
    rw [eq]
    exact ⟨Nat.ne_of_gt keep.1.1,rfl,rfl⟩
  by_cases top : i = K
  · exact ⟨r+1,top.symm ▸ h.root hr⟩
  rcases keep.2.resolve_left top with ⟨le,e,m,o⟩|⟨big,l,r'⟩
  · obtain ⟨j,f,eq⟩ := m.first
    refine ⟨leaves R j,?_⟩
    rw [h.slots.leaf f.1,leafCode,h.tree.top]
    have c := f.2
    rw [eq] at c ⊢
    simp [identify h.tree ⟨keep.1.1,le⟩ o,c,top]
  obtain ⟨j,gap⟩ := Gap.exists h.order h.pos h.tree keep.1 big l r'
  refine ⟨forks R j,?_⟩
  have span : Spans s N i (sample t G j).2 (sample t G (j+1)).2 :=
    ⟨big,gap.left,gap.right⟩
  have lt := ((h.tree.left keep.1 big).mp gap.left).2.trans_le
    ((h.tree.right keep.1 big).mp gap.right).2
  rw [h.slots.fork (Nat.lt_of_succ_lt gap.valid),gapCode,h.tree.top]
  simp [span.unique h.tree keep.1,gap.first,gap.second,lt,top]

end GMP.Near.Sample
