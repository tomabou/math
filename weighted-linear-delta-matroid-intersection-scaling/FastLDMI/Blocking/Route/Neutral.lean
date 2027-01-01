import FastLDMI.Blocking.Route.Mark
import FastLDMI.Core.Refine

/-! Failure excludes the closing pair in every regular extension.
Success leaves no nonempty regular set made only of ordinary pairs. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}


omit [Fintype V] [DecidableEq V] in
theorem mate_exists (m : Binary h) : ∃ f : V → V, ∀ i, h (f i) = h i ∧ f i ≠ i := by
  have one (i) : ∃ j, h j = h i ∧ j ≠ i := by
    by_cases e : h i = i
    · obtain ⟨j,⟨u,d⟩,_⟩ := m.other i
      exact ⟨j,u,fun w => d (by rw [w,e])⟩
    exact ⟨h i,m.fix i,e⟩
  exact Classical.axiomOfChoice one

omit [Fintype V] [DecidableEq V] in
theorem mate_iff {m : V → V} (b : Binary h) (g : ∀ i, h (m i) = h i ∧ m i ≠ i) :
    Whole h s ↔ Paired m s := by
  refine ⟨fun c => ⟨fun i k => c i k _ (g i).1,?_,fun i _ => (g i).2⟩,?_⟩
  · intro i _
    exact (b.two (g i).1 (g i).2 ((g (m i)).1.trans (g i).1)).resolve_right
      (g (m i)).2
  intro t i a j d
  exact (b.two (g i).1 (g i).2 d).elim (fun l => l.symm ▸ a)
    (fun l => l.symm ▸ t.mem a)

theorem if_any (c : Clean h B s) (d : Disjoint s N)
    (q : t ⊆ s ∪ N) (w : Whole h (t \ N)) (a : Reg B t)
    (p₀ : p ∈ t) (p₁ : p ∈ s) (r₀ : h r = h p) :
    ∃ i ∈ N, ∃ j ∈ N, i ≠ j ∧ ∃ u, Feasible h B s p r i j u := by
  obtain ⟨m,g⟩ := mate_exists c.binary
  by_contra! bad
  refine paired_refine c.alt a ((mate_iff c.binary g).mp w)
    (P:=fun e => p ∉ e) ?_ ?_ p₀
  · intro e l v z n a
    have m : e \ N ⊆ s := fun _ y =>
      (mem_union.mp (q (l (mem_sdiff.mp y).1))).resolve_right (mem_sdiff.mp y).2
    have u := (mate_iff c.binary g).mpr v
    have o : p ∈ e \ N := mem_sdiff.mpr ⟨a,disjoint_left.mp d p₁⟩
    have y : e = (e ∩ N) ∪ (e \ N) := by ext;grind
    rcases n with t|t
    · rw [y,card_eq_zero.mp t,empty_union] at z
      exact (show (e \ N).Nonempty from ⟨_,o⟩).ne_empty (c.none _ m u z)
    obtain ⟨i,j,l,n⟩ := card_eq_two.mp t
    rw [y,n] at z
    have mi : i ∈ N := (mem_inter.mp (show i ∈ e ∩ N by simp [n])).2
    have mj : j ∈ N := (mem_inter.mp (show j ∈ e ∩ N by simp [n])).2
    exact bad i mi j mj l _ ⟨m,u,insert_subset o (singleton_subset_iff.mpr (u p o _ r₀)),z⟩
  intro x y _ a b h
  exact (mem_union.mp h).elim a b

theorem Peak.clean (c : Clean h B s) (w : Peak h B s p r a b t)
    (i : a ∉ s) (j : b ∉ s) (o : Alt C) (g : Pivot B ({a,b} ∪ t) C) :
    Clean h C (s \ ({a,b} ∪ t)) := by
  have y : s \ ({a,b} ∪ t) = s \ t := by ext;grind
  refine ⟨c.binary,o,by rw [y];exact c.whole.diff w.1.2.1,?_⟩
  intro u m n z
  have d : Disjoint ({a,b} ∪ t) u := disjoint_left.mpr
    (fun _ l v => (mem_sdiff.mp (m v)).2 l)
  have q := (g.reg c.alt o u).mp z
  rw [symmDiff_eq_union d,union_assoc] at q
  have e := w.2 (t ∪ u) subset_union_left
    ⟨union_subset w.1.1 (m.trans sdiff_subset),w.1.2.1.join n,
      w.1.2.2.1.trans subset_union_left,q⟩
  ext x
  have r : x ∉ u := fun a =>
    (mem_sdiff.mp (m a)).2 (mem_union_right _ (e.symm ▸ (mem_union_right _ a) : x ∈ t))
  simp [r]

end
end FastLDMI.Blocking.Route
