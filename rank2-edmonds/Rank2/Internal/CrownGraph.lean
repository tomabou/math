import Rank2.Internal.CrownFrame

/-! The red graph on the leaves is the induced interaction graph.
Its complement is blue. A nontrivial module of this graph would give
a split after restoring the universal vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Set Rank2.Internal.Star
variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {k i j p q : Fin m}
    {S : Set (Fin m)}

structure Strong (W : Cells m K) (k : Fin m) : Prop extends Chart W k where
  prime : Naji.Prime (E W)

namespace Strong
variable (hc : Strong W k)
include hc

theorem size : 4 ≤ (leaves k).ncard := by
  have h := hc.prime.large
  have a := ncard_compl_add_ncard ({k} : Set (Fin m))
  rw [ncard_singleton] at a
  change 4 ≤ ({k}ᶜ : Set (Fin m)).ncard
  omega

theorem one (ha : S ⊆ leaves k) (hb : S ≠ leaves k)
    (hs : ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ leaves k \ S, E W i p → E W j p) : S.Subsingleton := by
  have t (i) (hi : i ∈ S) (j) (hj : j ∈ S) (p) (hp : p ∉ S) (e : E W i p) :
      E W j p := by
    by_cases hk : p = k
    · subst p; exact hc.full j (ha hj)
    exact hs i hi j hj p ⟨hk,hp⟩ e
  have r : Naji.Rectangle (E W) S Sᶜ := by
    intro i hi p hp e j hj q hq
    exact ⟨fun f => ⟨t i hi j hj p hp e,t j hj i hi q hq f⟩,fun h => t i hi j hj q hq h.2⟩
  apply (hc.prime.simple _ r).resolve_right
  intro ht
  apply hb
  refine Subset.antisymm ha (fun j hj => ?_)
  by_contra h
  exact hj (ht h (show k ∉ S from fun h => ha h rfl))

theorem spread (u : Bool) : Spread (Color (leaf W k) u) (leaves k) := by
  intro S ha hb he
  by_contra h
  have hs (i) (hi : i ∈ S) (j) (hj : j ∈ leaves k \ S) : E W i j ↔ u = false := by
    have hn : ¬ Color (leaf W k) u i j := fun e => hj.2 (he i hi j hj.1 e)
    cases u
    · have ne : i ≠ j := fun e => hj.2 (e ▸ hi)
      exact ⟨fun _ => rfl,fun _ => by by_contra hh; exact hn (hc.blue (ha hi) hj.1 ne hh)⟩
    · exact iff_of_false (fun e => hn (hc.red (ha hi) hj.1 e)) (by decide)
  have hi := hc.one ha h (fun i hi j hj p hp e => (hs j hj p hp).mpr ((hs i hi p hp).mp e))
  have t : leaves k \ S ≠ leaves k := by
    intro e
    obtain ⟨i,hi⟩ := hb
    exact (show i ∈ leaves k \ S by rw [e]; exact ha hi).2 hi
  have ht := hc.one (show leaves k \ S ⊆ leaves k from sdiff_subset) t (by
    intro i hi j hj p hp e
    have hp' : p ∈ S := by by_contra hn; exact hp.2 ⟨hp.1,hn⟩
    exact hc.prime.symm ((hs p hp' j hj).mpr ((hs p hp' i hi).mp (hc.prime.symm e))))
  have h₁ := ncard_le_one_iff_subsingleton.mpr hi
  have h₂ := ncard_le_one_iff_subsingleton.mpr ht
  have h₃ := ncard_sdiff_add_ncard_of_subset ha
  have := hc.size
  omega

theorem separate (h : Sound (leaf W k) (leaves k)) (he : i ≠ j) :
    ¬Kin (leaf W k) (leaves k) i j := by
  rintro ⟨S,hs,hi,hj⟩
  apply he
  refine hc.one hs.sub hs.proper ?_ hi hj
  intro x hx y hy p hp e
  exact (hc.red_iff h (hs.sub hy) hp.1).mp
    (hs.same _ hx _ hy _ hp (hc.red (hs.sub hx) hp.1 e))

theorem colors (h : Paint (leaf W k) (leaves k)) : BothColors (leaf W k) (leaves k) :=
  ⟨h,not_subsingleton_iff.mp (fun hs => by
    have := ncard_le_one_iff_subsingleton.mpr hs
    have := hc.size
    omega),hc.spread⟩

theorem anchor (h : Paint (leaf W k) (leaves k)) (hi : i ∈ leaves k) :
    Anchor (leaf W k) (leaves k) i :=
  ⟨hc.colors h,hi,fun _ _ hn => hc.separate h.toSound hn.symm⟩

end Strong
end Rank2.Internal.Crown

