import NR53.PoolNamed
import NR53.GrebeNonempty

/-! Separate children have disjoint identifiers. No optimality or sign restriction on the prices is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Substitute.Pool
open Matrix Finset Skew Wedge Wedge.Recover
variable {F : Type} [Field F] [DecidableEq F]
  {x r : Pool F} {E : Grid F} {g f : Child F IDs} {o : Results F IDs} {p N : ℕ}
  {V K Z : Type} [Fintype V]
  {M : Meaning F IDs V K Z} {e : Fin x.n ⊕ Fin x.n ≃ K}
variable {H : Type} {c : Channels F IDs V N}
  {Q : H → Tagged F (Fin N) (Fin p)} {a : V → H} {S : Set H}
  {block : H → Set (Fin p)} {t : Fin p → ℤ} {u : V → Bundle F IDs}

theorem Channels.split_ids (h : ∀ i, c.correct i (u i))
    (v : ∀ i, Q (a i) (chosen p (u i).2.2) = c.member i (u i).2.2)
    (m : Function.Injective a) (r : ∀ i, a i ∈ S)
    (q : ∀ j ∈ S, Recover.Priced (Q j) (block j) t) (d : S.PairwiseDisjoint block) :
    (↑(univ : Finset V) : Set V).PairwiseDisjoint (fun i => chosen p (u i).2.2) := by
  have b (i : V) : ↑(chosen p (u i).2.2) ⊆ block (a i) := by
    obtain ⟨_,_,_,k⟩ := (h i).actual
    rw [← v i] at k
    exact (q _ (r i) k).1
  intro i _ j _ e
  exact disjoint_left.mpr fun _ x y =>
    Set.disjoint_left.mp (d (r i) (r j) (m.ne e)) (b _ x) (b _ y)

theorem Channels.nonempty_ids (h : ∀ i, c.correct i (u i))
    (v : ∀ i, Q (a i) (chosen p (u i).2.2) = c.member i (u i).2.2)
    (q : ∀ i, UnitAtEmpty (Q (a i))) (d : ∀ i, atN N (u i).2.1 ≠ 0) :
    ∀ i, (chosen p (u i).2.2).Nonempty := by
  intro i
  have a := h i
  unfold Channels.correct at a
  rw [← v i] at a
  exact a.ids_nonempty (q i) (d i)

end NR53.Substitute.Pool
