import GeneralMatching.Forest.Blossoms

/-! 根または一組の兄弟にだけ価格を置くと、該当する辺に対する寄与は端点和となる。 -/
namespace GM
open Finset
noncomputable section
variable {A : Type} [AddCommMonoid A] {F : Tree} {g : Ends} {i j a b v e : ℕ} {S : Nodes}

def slice (S : Nodes) (p : ℕ → A) (i : ℕ) := if i ∈ S then p i else 0

namespace Tree

theorem height_slice (p : ℕ → A) (hs : S ⊆ F.I) (ha : a ∈ S) (hv : v ∈ F.D a)
    (uniq : ∀ i ∈ S, v ∈ F.D i → i = a) :
    F.height (slice S p) v = p a := by
  rw [height,sum_eq_single_of_mem a (mem_anc.mpr ⟨hs ha,hv⟩)]
  · exact if_pos ha
  · intro i hi ne
    exact if_neg (fun h => ne (uniq i h (mem_anc.mp hi).2))

theorem slice_root (p : ℕ → A) (hv : v ∈ F.I) : F.height (slice F.R p) v = p (F.top v) :=
  height_slice p F.roots (index hv) (located hv) (fun _ hi h => (top_eq hi h).symm)

theorem slice_child (p : ℕ → A) (hi : i ∈ F.I) (ha : a ∈ F.C i) (hv : v ∈ F.D a) :
    F.height (slice (F.C i) p) v = p a :=
  height_slice p (F.kids _ hi) ha hv (fun _ hj h => (F.split _ hi).uniq hj ha h hv)

theorem charge_root (p : ℕ → A) (ha : g.a e ∈ F.I) (hb : g.b e ∈ F.I)
    (he : External F g e) :
    charge F g (slice F.R p) e = p ((upper F g).a e) + p ((upper F g).b e) := by
  rw [outside _ he,slice_root p ha,slice_root p hb]; rfl

theorem charge_child (p : ℕ → A) (hi : i ∈ F.I) (h : Between F g i e) :
    charge F g (slice (F.C i) p) e = p ((F.lower i g).a e) + p ((F.lower i g).b e) := by
  obtain ⟨ha,hb,hu,hv,_⟩ := lower_edge hi h
  have hz : F.height (slice (F.C i) p) i = 0 := by
    apply sum_eq_zero
    exact fun _ hj => if_neg fun hk => not_ancestor hi hk hj
  have z := internal_edge (slice (F.C i) p) hi h
  rw [slice_child p hi ha hu,slice_child p hi hb hv,hz,add_zero,add_zero] at z
  exact z.symm

theorem charge_vanish (p : ℕ → A) (h : ∀ i ∈ F.I, Crosses g (F.D i) e → p i = 0) :
    charge F g p e = 0 := by
  refine sum_eq_zero fun i hi => ?_
  split
  · exact h _ hi ‹_›
  · rfl

theorem crosses_below (hi : i ∈ F.I) (h : Between F g i e)
    (hj : j ∈ F.I) (hc : Crosses g (F.D j) e) : j ∈ F.D i ∧ j ≠ i := by
  obtain ⟨hu,hv⟩ := deeper hi h
  have hn : i ∉ F.D j := fun he => hc.elim
    (fun t => t.2 (descend hj he hv)) (fun t => t.2 (descend hj he hu))
  have hab := hc.elim (fun t => chain hj hi t.1 hu) (fun t => chain hj hi t.1 hv)
  exact ⟨hab.resolve_right hn,fun eq => hn (eq ▸ F.self _ hj)⟩

theorem internal_root (p : ℕ → A) (hi : i ∈ F.I) (h : Between F g i e) :
    charge F g (slice F.R p) e = 0 := by
  apply charge_vanish
  intro j hj hc
  obtain ⟨hd,ne⟩ := crosses_below hi h hj hc
  exact if_neg (fun hr => ne (root_ne hr hi hd).symm)

theorem internal_child (p : ℕ → A) (hi : i ∈ F.I) (hj : j ∈ F.I)
    (sm : i ∉ F.D j) (h : Between F g j e) : charge F g (slice (F.C i) p) e = 0 := by
  apply charge_vanish
  intro k hk hc
  obtain ⟨hd,ne⟩ := crosses_below hj h hk hc
  exact if_neg (fun he => sm (strict_parent hi he hj hd ne.symm))

end Tree
end
end GM
