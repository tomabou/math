import GMP.Tree
import GMP.Tour.Input

/-!
# Canonical DFS starts and laminarity

The active chart rows have distinct left endpoints covering every
preorder number. Two of the completed tree's fundamental cuts cannot
realize all four combinations of sides. This gives a nested interval
description even without using the stack after the traversal.
-/

namespace GMP.Tour.Spanning

variable {V E e f : ℕ} {home : ℕ → ℕ} {onTree : ℕ → Bool} {P Q : ℕ → Prop}

theorem missing (h : Spanning V E home onTree)
    (a : Cut V E home onTree e P) (b : Cut V E home onTree f Q) (ne : e ≠ f) :
    ¬ (∀ X Y : Prop, ∃ u < V, (P u ↔ X) ∧ (Q u ↔ Y)) := by
  classical
  intro all
  let X := P (home (arc V f false))
  let Y := Q (home (arc V e false))
  obtain ⟨u,hu,p,q⟩ := all (¬ X) (¬ Y)
  obtain ⟨v,hv,yes,_⟩ := all X Y
  let R := fun x => (P x ↔ ¬ X) ∧ (Q x ↔ ¬ Y)
  have keep : ∀ j < E, onTree j = true →
      (R (home (arc V j false)) ↔ R (home (arc V j true))) := by
    intro j hj live
    have ca := a j hj live
    have cb := b j hj live
    by_cases ej : j = e
    · subst j
      have same := not_not.mp (mt cb.mp ne)
      have absent : ¬ (Q (home (arc V e false)) ↔ ¬ Y) := iff_not_self
      simp only [R,← same,absent,and_false]
    have sa := not_not.mp (mt ca.mp ej)
    by_cases fj : j = f
    · subst j
      have absent : ¬ (P (home (arc V f false)) ↔ ¬ X) := iff_not_self
      simp only [R,← sa,absent,false_and]
    have sb := not_not.mp (mt cb.mp fj)
    simp only [R,sa,sb]
  have hit := h.connected R keep u hu v hv ⟨p,q⟩
  exact iff_not_self (yes.symm.trans hit.1)

end GMP.Tour.Spanning

namespace GMP.Tree

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {w : Stage n m} {a : Machine} {z : Array Row}

/-- Complete linear-time chart annotation for constructing the binary tree. -/
structure Sorted (n : ℕ) (z : Array Row) (high : ℕ → ℕ) : Prop where
  lower : ∀ i < n, i < high i
  upper : ∀ i < n, high i ≤ n
  child : ∀ i < n, ∀ j, i ≤ j → j < high i → high j ≤ high i
  starts : ∀ i < n, ∃ j < z.size, row z j = (true,i,high i)
  active : ∀ j, (row z j).1 = true → ∃ i < n, row z j = (true,i,high i)
  distinct : ∀ i < n, ∀ a b, row z a = (true,i,high i) →
    row z b = (true,i,high i) → a = b

open GMP.Tour

theorem Chart.certificate (chart : Chart G s z) {i : ℕ} {I : ℕ × ℕ}
    (active : row z i = (true,I)) :
    ∃ j < 2*m+n, i = j+1 ∧ Cut (n+1) (2*m+n) (home G) (chartOn z) j
      (Embedded.sideOf chart I) := by
  have nz : i ≠ 0 := by
    rintro rfl
    simp [chart.null,blank] at active
  have up : i ≤ 2*m+n := by
    by_contra! large
    simp [chart.aux _ large,blank] at active
  let j := i-1
  have hi : i = j+1 := by unfold j; omega
  have small : j < 2*m+n := by omega
  refine ⟨j,small,hi,?_⟩
  rw [hi] at active
  have mem : chartOn z j = true := congrArg Prod.fst active
  have h := embedded chart
  rcases edge_cases small with ⟨e,he⟩|⟨v,hv⟩
  · rw [he] at active mem ⊢
    have live := (h.ordinary _).mp mem
    rw [slot_eq,chart.selected _ live] at active
    have eq := congrArg Prod.snd active
    exact (show chart.cut e = I from eq) ▸ h.ordinary_cut _ live
  rw [hv] at active mem ⊢
  have live := (h.active _).mp mem
  rw [show rootSlot m v + 1 = rootId m v from rfl,chart.root _ live] at active
  have eq := congrArg Prod.snd active
  exact (show chart.roots v = I from eq) ▸ h.root_cut _ live

theorem Chart.nested (chart : Chart G s z) {i j : ℕ} {I J : ℕ × ℕ}
    (a : row z i = (true,I)) (b : row z j = (true,J))
    (lower : I.1 < J.1) (touch : J.1 < I.2) (bound : J.2 ≤ n) :
    J.2 ≤ I.2 := by
  classical
  by_contra! cross
  obtain ⟨e,_,ei,ca⟩ := chart.certificate a
  obtain ⟨f,_,fj,cb⟩ := chart.certificate b
  have ne : e ≠ f := by
    intro eq
    rw [show j = i by omega,a] at b
    simp only [Prod.mk.injEq,true_and] at b
    exact lower.ne (congrArg Prod.fst b)
  apply (embedded chart).spanning.missing ca cb ne
  intro X Y
  have atRank (k : ℕ) (lt : k < n)
      (p : inside I k ↔ X) (q : inside J k ↔ Y) :
      ∃ u < n+1, (Embedded.sideOf chart I u ↔ X) ∧ (Embedded.sideOf chart J u ↔ Y) := by
    let v := chart.rank.symm ⟨k,lt⟩
    refine ⟨v.val,by omega,?_⟩
    simpa [Embedded.sideOf_at,v] using And.intro p q
  by_cases x : X <;> by_cases y : Y
  · exact atRank J.1 (by omega) (by simp [inside,x]; omega) (by simp [inside,y]; omega)
  · exact atRank I.1 (by omega) (by simp [inside,x]; omega) (by simp [inside,y]; omega)
  · exact atRank I.2 (by omega) (by simp [inside,x]) (by simp [inside,y]; omega)
  · exact ⟨n,by omega,by simp [Embedded.sideOf_top,x,y]⟩


theorem Finished.active_id (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) {j : ℕ}
    (live : (row z j).1 = true) : ∃ x, w.k x = j := by
  have no : ∀ e ∉ Instance.positions s, slot e < 2*m → inputId e ≠ j := by
    intro e miss small same
    rw [← same,p.other _ miss small] at live
    contradiction
  by_contra! bad
  rw [p.kept j no,h.written.rest j (fun x _ => bad x)] at live
  contradiction

theorem Finished.sorted (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) : ∃ high, Sorted n z high := by
  obtain ⟨rank,hr⟩ := h.ranks
  obtain ⟨chart⟩ := h.chart p
  let high := fun i => if hi : i < n then w.t.stop (rank.symm ⟨i,hi⟩) else 0
  have bound (i : ℕ) (hi : i < n) : i < high i ∧ high i ≤ n := by
    have bd := h.bound (rank.symm ⟨i,hi⟩)
    simp only [high,dite_eq_left hi]
    simpa only [interval,Tour.span,← hr,Equiv.apply_symm_apply] using bd
  have starts (i : ℕ) (hi : i < n) : ∃ j < z.size, row z j = (true,i,high i) := by
    let x := rank.symm ⟨i,hi⟩
    refine ⟨w.k x,?_,?_⟩
    · have := h.sound.tickets.bounds (h.all x).1
      rw [p.size,capacity]
      omega
    rw [h.kept p]
    simp [Tour.span,← hr,x,high,hi]
  have locate (j : ℕ) (live : (row z j).1 = true) :
      ∃ x, w.k x = j ∧ row z j = (true,(rank x).val,high (rank x).val) := by
    obtain ⟨x,rfl⟩ := h.active_id p live
    refine ⟨x,rfl,?_⟩
    simp [h.kept p,Tour.span,← hr,high]
  refine ⟨high,fun _ hi => (bound _ hi).1,fun _ hi => (bound _ hi).2,?_,starts,?_,?_⟩
  · intro i hi j le lt
    rcases le.eq_or_lt with rfl|small
    · exact le_rfl
    have hj := lt.trans_le (bound _ hi).2
    obtain ⟨x,_,hx⟩ := starts _ hi
    obtain ⟨y,_,hy⟩ := starts _ hj
    exact chart.nested hx hy small lt (bound _ hj).2
  · intro j live
    obtain ⟨x,_,eq⟩ := locate _ live
    exact ⟨_,(rank x).isLt,eq⟩
  intro i _ j k first second
  obtain ⟨x,hx,ex⟩ := locate j (congrArg Prod.fst first)
  obtain ⟨y,hy,ey⟩ := locate k (congrArg Prod.fst second)
  have same := ex.symm.trans (first.trans (second.symm.trans ey))
  have eq : rank x = rank y := Fin.ext (congrArg (fun r : Row => r.2.1) same)
  exact hx.symm.trans ((congrArg w.k (rank.injective eq)).trans hy)

theorem setup_sorted (forest : G.Feasible s) :
    let z := setup (GMP.encode G,GMP.mask s)
    z.1.1 = (GMP.encode G,GMP.mask s) ∧ Nonempty (Chart G s z.1.2) ∧
    (∃ high, Sorted n z.1.2 high) ∧ z.2 ≤ 52 + 57*n + 224*m := by
  obtain ⟨⟨q,offers,sz,rep⟩,c₁⟩ := adjacency_spec G s
  obtain ⟨⟨w,h⟩,c₂⟩ := traverse_spec forest offers sz rep
  obtain ⟨rows,c₃⟩ := finish_spec h
  change (setup (board G s)).1.1 = board G s ∧ Nonempty (Chart G s (setup (board G s)).1.2)
    ∧ (∃ high, Sorted n (setup (board G s)).1.2 high) ∧ (setup (board G s)).2 ≤ _
  simp only [setup,Cost.bind,params_eq,Reduction.ArrayCode.keep]
  exact ⟨trivial,h.chart rows,h.sorted rows,by omega⟩

end GMP.Tree
