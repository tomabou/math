import Rank2.OnlineSecant.Allocation
import Rank2.Forest.Secant
import Rank2.OnlinePile.Pair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

theorem monotone (m : ℕ) : (List.finRange m).Pairwise (· ≤ ·) :=
  (List.pairwise_lt_finRange m).imp (fun h => h.le)

theorem ordered_axes (B : Support m) :
    axesList B = ordered (Finset.univ.filter fun i => B i) := by
  apply List.Perm.eq_of_pairwise' ((monotone m).filter B)
  · exact (pairwise_ordered _).imp fun h => h.le
  apply (List.perm_ext_iff_of_nodup (axes_nodup B) (nodup_ordered _)).mpr
  intro i
  simp [axes_mem]

variable [Fintype I] [Address I]
def Aligned (σ : I ↪ Fin m) := ∀ i, Address.key i = (σ i).val

theorem Aligned.width (h : Aligned σ) : Fintype.card I ≤ m := by
  simpa using Fintype.card_le_of_injective σ σ.injective

theorem Aligned.listed (h : Aligned σ) (z : Support m)
    (hz : ∀ i, z i = true ↔ i ∈ Set.range σ) :
    axesList z = (ordered Finset.univ).map σ := by
  have ho : ((ordered Finset.univ).map σ).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    apply (pairwise_ordered _).imp
    intro i j he
    rw [h,h] at he
    exact he.le
  apply List.Perm.eq_of_pairwise' ((monotone m).filter z) ho
  refine (List.perm_ext_iff_of_nodup (axes_nodup z) ((nodup_ordered _).map σ.injective)).mpr ?_
  intro i
  simp [axes_mem,hz,Set.mem_range]

theorem Aligned.reduce (h : Aligned σ) (P : I → Prop) :
    Aligned (Function.Embedding.subtype P |>.trans σ) :=
  fun i => h i.val

theorem Aligned.strict (h : Aligned σ) (i j : I) :
    Address.key i < Address.key j ↔ σ i < σ j := by rw [h,h];rfl

end Rank2.OnlineSecant

