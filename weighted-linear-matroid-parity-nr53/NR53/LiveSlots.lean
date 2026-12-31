import NR53.FullCost

/-! Remove all zero-length slots. Relabeling the active cuts preserves
every crossing sum. In particular it preserves weak dual feasibility. -/
set_option autoImplicit false
namespace NR53
open Finset Phase
variable {F : Type} [Field F] {r p h e n : ℕ} {D : Prices r e} {f : Fin n → Fin e}

namespace Prices

def select (D : Prices r e) (f : Fin n → Fin e) : Prices r n :=
  ⟨D.price,D.side ∘ f,D.len ∘ f⟩

theorem select_between (l : Labels D.live f) (S T : Selection r) :
    (D.select f).between S T = D.between S T := by
  change (∑ i, D.crosses S T (f i)) = ∑ i, D.crosses S T i
  rw [l.sum]
  apply sum_subset (subset_univ _)
  intro i _ h
  have z := Nat.eq_zero_of_not_pos (mt mem_live.mpr h)
  simp [crosses,z]

theorem select_dist (l : Labels D.live f) (x y) :
    (D.select f).dist x y = D.dist x y := select_between l _ _

theorem select_total (l : Labels D.live f) : (D.select f).total = D.total := by
  change (∑ i, (D.len (f i) : ℤ)) = ∑ i, (D.len i : ℤ)
  rw [l.sum (fun j => (D.len j:ℤ))]
  apply sum_subset (subset_univ _)
  intro i _ h
  simp [Nat.eq_zero_of_not_pos (mt mem_live.mpr h)]

end Prices

theorem Compact.select {L : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e} (s : Compact L w J A D)
    (l : Labels D.live f) : Compact L w J A (D.select f) := by
  have w' : Weak A (Compact.charges h w) (D.select f) := by
    refine ⟨fun i => s.weak.odd (f i),fun i x y nz => ?_⟩
    rw [Prices.select_dist l]
    exact s.weak.localBound i x y nz
  refine ⟨⟨s.basis,s.extension,s.neat,w',?_,fun i j => s.nest (f i) (f j),?_⟩,?_,s.clear⟩
  · rw [Weak.lower,Prices.select_total l]
    exact s.attained
  · intro x hx y hy
    rw [Prices.select_dist l]
    exact s.coherent x hx y hy
  · intro i _ j _ u
    exact l.inj (s.simple _ (l.member _) _ (l.member _) u)

namespace Forest
def repack (t : TreeData) : TreeData :=
  (count t,t.2.1,tab (fun _ => false) (count t) (fun j => t.2.2.1 ((edges t).2 j)),
    tab 0 (count t) (fun j => t.2.2.2 ((edges t).2 j)))

theorem repack_spec (m : ℕ) (t : TreeData) :
    ∃ f : Fin (count t) → Fin t.1, Labels (readTree m t).live f ∧
      readTree m (repack t) = (readTree m t).select f := by
  obtain ⟨f,l,a⟩ := (listing t).labels (P := (readTree m t).live) (fun i => by simp [readTree])
  refine ⟨f,l,?_⟩
  dsimp only [readTree,repack,Prices.select,Function.comp_def]
  congr 1
  · funext i
    simp only [tab_in _ _ i.isLt,← a i]
    rfl
  · funext i
    rw [tab_in _ _ i.isLt,← a i]
    rfl

variable {I : Type*} [DecidableEq F] {t : I → TreeData} {T : I → ℝ}

theorem paid_repack (q : Budget T) (l : ∀ i, ((t i).1:ℝ) ≤ T i) :
    Paid F t (fun i => repack (t i)) T := by
  have p := Paid.input (F := F) (a := t) (T := T)
  have a := Fixed.var (F := F) (X := TreeData × ℕ)
  have e := Fixed.left.enumerate ((Fixed.num 0).lt
    (a.fst.snd.snd.snd.get a.snd)) t q l
  have b := Fixed.var (F := F) (X := (TreeData × Ids) × ℕ)
  have v := b.fst.snd.snd.get b.snd
  have y := b.fst.fst.snd.snd
  have z := p.pair e
  have m := fun i => le_trans (Nat.cast_le.mpr (count_le (t i))) (l i)
  have cuts := z.seq (Fixed.right.fst.payTab (Fixed.bit false).empty (y.fst.get v) _ q m)
  have len := z.seq (Fixed.right.fst.payTab (.num 0) (y.snd.get v) _ q m)
  exact e.fst.pair (p.snd.fst.pair (cuts.pair len))

end Forest
end NR53
