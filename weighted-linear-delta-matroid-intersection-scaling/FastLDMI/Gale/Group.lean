import FastLDMI.Gale.Arrange
import FastLDMI.Spoke.Main

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


variable {F : V → Site V K} {U : Finset V} {i : V}

theorem enumerate (d : Axis V) (U : Finset V) :
    Function.Injective (point d U) ∧ (∀ i, point d U i ∈ U) ∧
    ∀ i ∈ U, ∃ j, point d U j = i := by
  rw [point,compact_result]
  refine ⟨fun i j e => Fin.ext ?_,fun i => mem_order.mp (List.get_mem _ i),?_⟩
  · rw [←List.get_idxOf (order_nodup d U) i,e,List.get_idxOf (order_nodup d U) j]
  intro v y
  have t : (order d U).idxOf v < (order d U).length :=
    List.idxOf_lt_length_iff.mpr (mem_order.mpr y)
  exact ⟨⟨_,t⟩,List.getElem_idxOf t⟩

theorem night (d : Axis V) (F : V → Site V K) (U : Finset V) (i : V) :
    dark (F ∘ point d U) univ i ↔ dark F U i := by
  obtain ⟨_,l,q⟩ := enumerate d U
  refine ⟨?_,fun g j _ => g _ (l j)⟩
  intro n j m
  obtain ⟨k,rfl⟩ := q _ m
  exact n k (mem_univ _)

theorem View.pack (w : View h B s f F U) (d : Axis V) :
    View h B s f (F ∘ point d U) univ := by
  obtain ⟨a,l,q⟩ := enumerate d U
  refine ⟨w.calm,fun i _ => w.sub _ (l i),fun i _ => w.active _ (l i),
    fun i _ j _ z => w.disjoint _ (l i) _ (l j) (a.ne z),
    fun i _ j _ z => w.orth _ (l i) _ (l j) (a.ne z),
    fun i _ => w.source _ (l i),
    fun i n k => w.off _ n ((night _ _ _ _).mp k),
    fun i n k j _ => w.vanish _ n ((night _ _ _ _).mp k) _ (l j),?_⟩
  intro r
  rw [w.exact]
  refine ⟨?_,fun ⟨j,_,k⟩ => ⟨_,l j,k⟩⟩
  rintro ⟨j,m,g⟩
  obtain ⟨i,rfl⟩ := q _ m
  exact ⟨i,mem_univ _,g⟩

theorem size {M : Model D} (w : T.Valid M) (e : Spoke.Fan D H) :
    (roots T).card ≤ Hᶜ.card+1 := by
  have t : roots T ⊆ (univ.image D.hub).image T.tag := by
    intro i n
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ _),
      (w.shape.star i).trans (mem_roots.mp n).1⟩
  exact (card_le_card t).trans (card_image_le.trans e.bound)


end
end FastLDMI.Gale
