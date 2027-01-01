import FastLDMI.Shoal.Refine

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

namespace Stop
variable {e e' : Stop V n} (z : Plan h q B A p H l r P t)
    (b : TJ.Many.Rule q B t ∅ m l B F j₀)
include z b


theorem covers (w : Trial h t l i s) (u : x ⬝ᵥ axis B i s ≠ 0) :
    ∃ e : Stop V n, ok l e ∧ x ⬝ᵥ col F e ≠ 0 ∧
      ∀ v, ok l v → side F v ⊆ s → l.idxOf i ≤ l.idxOf (fromArm j₀ v) →
        rank l v ≤ rank l e → v = e ∧ side F v = s ∧ fromArm j₀ v = i := by
  by_cases y : s = ∅
  · subst s
    refine ⟨.inr i,w.arm,by simpa [col,axis] using u,?_⟩
    rintro (a|j) a₀ a₁ a₂ a₃
    · exact ((b.pick a).1.nonempty.ne_empty (subset_empty.mp a₁)).elim
    change n + l.idxOf j ≤ n + l.idxOf i at a₃
    have k := (List.idxOf_inj w.arm).mp (le_antisymm a₂ (Nat.le_of_add_le_add_left a₃))
    change i = j at k;subst j;exact ⟨rfl,rfl,rfl⟩
  have e := Trial.packet z w y
  rw [axis,if_neg y] at u
  obtain ⟨k,a⟩ := Book.exists_first (F := F) (r := x) (by
    intro g
    apply u
    rw [dotProduct_comm]
    rw [support_dot (((e.broken z.tail.clean).flat _).1.1.mono e.sub)
      (w := 0) (b.miss _ (blank _ _ _) g),dotProduct_zero])
  refine ⟨.inl k,trivial,a.2,?_⟩
  rintro (j|j) o n₁ n₂ n₃
  · change j.val ≤ k.val at n₃
    have d := b.best x (blank _ _ _) k a
    by_cases y : j = k
    · subst j
      obtain ⟨e,v⟩ := d _ n₁ e i w.arm n₂ (((e.broken z.tail.clean).signal _ _).mpr u)
      exact ⟨rfl,e,v.symm⟩
    have h : j < k := lt_of_le_of_ne (show j ≤ k from n₃) y
    exact (u (no_shadow z b (a := j) (fun c y => a.1 _ (y.trans h))
      (a.1 _ h) e n₁ w.arm n₂)).elim
  change n + l.idxOf j ≤ k.val at n₃; omega

end Stop


end
end FastLDMI.Shoal
