import NR15.Tier.Weighted
import NR15.Tier.Reweight

/-! An actual profile computes exactly the greedy labels for a strict
order. The statement also covers an injective embedding of the
columns into a smaller coordinate space. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule OrderDual
variable {F K M N Y L W : Type} [Field F] [LinearOrder K] [Preorder W]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {v : Y → M} {key : Y → K} {l : L → Y} {w : Y → W}

theorem Tiers.greedy_eq (h : Tiers F v (toDual ∘ key) l)
    (inj : Function.Injective key) : range l = greedy F v key := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩ e
    apply (linearIndependent_iff_notMem_span.mp h.independent i)
    refine before_le ?_ e
    intro y hy
    refine above_le ?_ (h.expand (y := y) le_rfl)
    intro j hj
    have p : key (l j) < key (l i) := lt_of_le_of_lt hj hy
    have ne : j ≠ i := fun eq => p.ne (congrArg (key ∘ l) eq)
    exact subset_span ⟨j,⟨Set.mem_univ j,ne⟩,rfl⟩
  · intro y hy
    by_contra miss
    apply hy
    refine above_le ?_ (h.expand (y := y) le_rfl)
    intro j hj
    have p : key (l j) ≤ key y := hj
    have n : key (l j) ≠ key y := fun eq => miss ⟨j,inj eq⟩
    exact mem_before F v (p.lt_of_ne n)

theorem Tiers.of_linear (e : M →ₗ[F] N) (r : N →ₗ[F] M)
    (ret : ∀ y, r (e (v y)) = v y) (h : Tiers F (e ∘ v) w l) :
    Tiers F v w l := by
  constructor
  · exact LinearIndependent.of_comp e h.independent
  · intro d
    have eq : r ∘ (e ∘ v) = v := funext ret
    have k := h.map r d
    rw [eq] at k
    exact k

namespace Profile
open NR53 NR53.Elim
variable [DecidableEq F] {n m : ℕ}

theorem labels (X : Grid F) (key : Fin m → K) (inj : Function.Injective key)
    (ord : Antitone key) :
    range (pivot (min n m) m (profile n m X)) = greedy F (block n m X).col key :=
  (profile_tiers (toDual ∘ key) ord X).greedy_eq inj

theorem weighted_labels (X : Grid F) (v : Mem ℤ) (key : Fin m → K)
    (inj : Function.Injective key)
    (order : ∀ i j : Fin m, v i.val ≤ v j.val → key j ≤ key i) :
    range (pivot (min n m) m (weighted n m X v)) = greedy F (block n m X).col key :=
  (weighted_tiers v (toDual ∘ key) order n X).greedy_eq inj

theorem real_tiers {u : Fin m → M} {w : Fin m → W}
    (X : Grid F) (v : Mem ℤ) (order : ∀ i j : Fin m, v i.val ≤ v j.val → w i ≤ w j)
    (e : M →ₗ[F] (Fin n → F)) (r : (Fin n → F) →ₗ[F] M)
    (ret : ∀ y, r (e (u y)) = u y)
    (sc : ∀ y, ∃ t : F, t ≠ 0 ∧ (block n m X).col y = t • e (u y)) :
    Tiers F u w (pivot (min n m) m (weighted n m X v)) :=
  Tiers.of_linear e r ret ((Tiers.rescale_iff sc).mp (weighted_tiers v w order n X))

end Profile
end NR15.Tier
