import Rank2.Internal.SackRadial
import Rank2.Internal.ReclassSame
import Rank2.Prime.HalfMagnitude

/-! Two consequences of the squared edge weights have subtraction-free
support versions. They suffice for specialization over any field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent Standard Half Full Positive Far)
open Pulse (Rigid Includes)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K I : Type} [Field K]
    {W Z : Cells m K} {Y : I → Cells m K} {σ : Fin n → Fin m}
    {i j k l a b c d x y u v : Fin m}

structure Slope (W Z : Cells m K) : Prop where
  base : Graph (Edge W)
  fresh : Naji.Prime (Edge Z)
  some : ∃ i, Positive W i
  grows : Includes W Z
  cover : ∀ ⦃i j⦄, Edge Z i j → Positive Z i ∨ Positive Z j
  share : ∀ ⦃i j k a b⦄, Edge Z i j → Edge Z k j → gap Z i a ≠ 0 → gap Z k b ≠ 0 →
    (Edge W i j ∧ gap W k b ≠ 0 ↔ Edge W k j ∧ gap W i a ≠ 0)
  both : ∀ ⦃i j a b⦄, Edge Z i j → gap Z i a ≠ 0 → gap Z j b ≠ 0 →
    (Edge W i j ↔ gap W i a ≠ 0 ∧ gap W j b ≠ 0)

def Warm (W Z : Cells m K) (i : Fin m) :=
  Positive W i ∨ (¬Positive Z i ∧ ∃ k, Edge W k i ∧ Positive W k)

namespace Slope
variable (h : Slope W Z)
include h

theorem propagate (he : Edge W i j) (hi : Warm W Z i) : Warm W Z j := by
  rcases hi with hi|⟨hn,k,ek,c,hc⟩
  · by_cases hj : Positive Z j
    · obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      exact .inl ⟨b,((h.both (h.grows.edge he) (h.grows.gap ha) hb).mp he).2⟩
    exact .inr ⟨hj,_,he,hi⟩
  obtain ⟨b,hb⟩ := (h.cover (h.grows.edge he)).resolve_left hn
  have ej := h.base.symm he
  exact .inl ⟨b,((h.share (h.grows.edge ek) (h.grows.edge ej)
    (h.grows.gap hc) hb).mpr ⟨ej,hc⟩).2⟩

theorem warm (i : Fin m) : Warm W Z i := by
  obtain ⟨j,hj⟩ := h.some
  by_contra he
  obtain ⟨u,hu,v,hv,e⟩ := h.base.meet {j | Warm W Z j} ⟨j,.inl hj⟩ ⟨i,he⟩
  exact hv (h.propagate e hu)

theorem present (e : Positive Z i) : Positive W i :=
  (h.warm i).resolve_right fun g => g.1 e

theorem old (e : Edge Z i j) (hi : Positive W i) : Edge W i j := by
  obtain ⟨a,ha⟩ := hi
  rcases h.warm j with ⟨b,hb⟩|⟨_,k,ek,b,hb⟩
  · exact (h.both e (h.grows.gap ha) (h.grows.gap hb)).mpr ⟨ha,hb⟩
  exact ((h.share e (h.grows.edge ek) (h.grows.gap ha)
    (h.grows.gap hb)).mpr ⟨ek,ha⟩).1

theorem same : Edge Z = Edge W := by
  ext i j
  refine ⟨?_,fun e => h.grows.edge e⟩
  intro e
  rcases h.cover e with hi|hj
  · exact h.old e (h.present hi)
  exact h.base.symm (h.old (h.fresh.symm e) (h.present hj))

end Slope

theorem covers (h : Rigid W) (e : Edge W i j) : Positive W i ∨ Positive W j := by
  rcases h.kind with hf|hs
  · by_contra! hh
    apply h.prime.twin (h.prime.ne e)
    intro k ki kj
    exact iff_of_true (by_contra fun g => hh.1 ⟨k,hf ⟨ki.symm,not_ne_iff.mp g⟩⟩)
      (by_contra fun g => hh.2 ⟨k,hf ⟨kj.symm,not_ne_iff.mp g⟩⟩)
  exact or_iff_not_imp_right.mpr (hs.separated e).mpr

theorem old_both (h : Rigid W) (hf : Full W) :
    ∃ i j, Edge W i j ∧ Positive W i ∧ Positive W j := by
  obtain ⟨i,j,hi⟩ := (show ∃ i j, gap W i j ≠ 0 by
    by_contra! he; exact h.marked he)
  by_cases ex : ∃ k, ¬Positive W k
  · obtain ⟨k,hk⟩ := ex
    obtain ⟨x,y,_,xk,_,yk,e⟩ := Exchange.two_away h.prime i k
    have aux (l) (hl : l ≠ k) : Positive W l := by
      by_contra g
      apply h.prime.twin hl
      intro p hp hp'
      exact iff_of_true (by_contra fun e => g ⟨_,hf ⟨hp.symm,not_ne_iff.mp e⟩⟩)
        (by_contra fun e => hk ⟨_,hf ⟨hp'.symm,not_ne_iff.mp e⟩⟩)
    exact ⟨x,y,e,aux x xk,aux y yk⟩
  obtain ⟨k,e⟩ := h.prime.has i
  exact ⟨i,k,e,⟨_,hi⟩,by_contra fun g => ex ⟨_,g⟩⟩

end Rank2.Internal.Sack
