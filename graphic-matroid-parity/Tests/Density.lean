import GMP.Preprocess
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting usable pair types on the active vertices

There are at most choose(choose(a,2),2) retained labels. Shared
vertices between the two edges are permitted. Reversing either
edge or the pair as a whole cannot change this bound.
-/

namespace GMP.Density

open Finset

private theorem two {α : Type} [DecidableEq α] {a b c d : α}
    (eq : ({a,b} : Finset α) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have u : a ∈ ({c,d} : Finset α) := by rw [← eq]; simp
  have v : b ∈ ({c,d} : Finset α) := by rw [← eq]; simp
  have w : c ∈ ({a,b} : Finset α) := by rw [eq]; simp
  have z : d ∈ ({a,b} : Finset α) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at u v w z
  grind

variable {n m : ℕ}

private def ends (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

private theorem edge_inj {e f : Fin n × Fin n} (a : e.1 ≤ e.2) (b : f.1 ≤ f.2)
    (h : ends e = ends f) : e = f := by
  rcases two h with ⟨x,y⟩ | ⟨x,y⟩
  · exact Prod.ext x y
  apply Prod.ext <;> omega

variable (G : Instance (Fin n) (Fin m))

private def label (p : Fin m) := ({ends (G.key p).1,ends (G.key p).2} : Finset _)

private theorem ordered (p : Fin m) : toLex (G.key p).1 ≤ toLex (G.key p).2 := by
  simp only [Instance.key,Instance.canonical,Instance.slot]
  split
  · exact ‹_›
  · exact le_of_not_ge ‹_›

private theorem lower (e : Fin m × Bool) :
    (G.canonical.edge e).1 ≤ (G.canonical.edge e).2 := min_le_max

private theorem inj (p q : Fin m) (eq : label G p = label G q) : G.key p = G.key q := by
  rcases two eq with ⟨x,y⟩ | ⟨x,y⟩
  · exact Prod.ext (edge_inj (lower G (p,false)) (lower G (q,false)) x)
      (edge_inj (lower G (p,true)) (lower G (q,true)) y)
  have a : (G.key p).1 = (G.key q).2 :=
    edge_inj (lower G (p,false)) (lower G (q,true)) x
  have b : (G.key p).2 = (G.key q).1 :=
    edge_inj (lower G (p,true)) (lower G (q,false)) y
  have h := ordered G p
  rw [a,b] at h
  have c := toLex.injective (le_antisymm h (ordered G q))
  exact Prod.ext (a.trans c) (b.trans c.symm)

private theorem active {p : Fin m} (hp : p ∈ G.retained) (b : Bool) :
    ends (G.canonical.edge (p,b)) ⊆ G.active := by
  have l := G.active_left hp (G.slot (p,b)).2
  have r := G.active_right hp (G.slot (p,b)).2
  change (G.edge (G.slot (p,b))).1 ∈ _ at l
  change (G.edge (G.slot (p,b))).2 ∈ _ at r
  unfold ends Instance.canonical Instance.orient
  rcases le_total (G.edge (G.slot (p,b))).1 (G.edge (G.slot (p,b))).2 with e|e
  · simp [min_eq_left e,max_eq_right e,insert_subset_iff,l,r]
  · simp [min_eq_right e,max_eq_left e,insert_subset_iff,l,r]

private theorem member {p : Fin m} (hp : p ∈ G.retained) :
    label G p ∈ (G.active.powersetCard 2).powersetCard 2 := by
  obtain ⟨a,b,c⟩ := (G.mem_retained.mp hp).1
  have first : ends (G.key p).1 ∈ G.active.powersetCard 2 :=
    mem_powersetCard.mpr ⟨active G hp false,card_pair_eq_two_iff.mpr a⟩
  have second : ends (G.key p).2 ∈ G.active.powersetCard 2 :=
    mem_powersetCard.mpr ⟨active G hp true,card_pair_eq_two_iff.mpr b⟩
  have different : ends (G.key p).1 ≠ ends (G.key p).2 :=
    fun h => c (edge_inj (lower G (p,false)) (lower G (p,true)) h)
  exact mem_powersetCard.mpr ⟨by simp [label,insert_subset_iff,first,second],
    card_pair_eq_two_iff.mpr different⟩

theorem retained_le :
    G.retained.card ≤ (G.active.card.choose 2).choose 2 := by
  have h : G.retained.image (label G) ⊆ (G.active.powersetCard 2).powersetCard 2 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact member G hp
  have unique : Set.InjOn (label G) G.retained :=
    fun p hp q hq e => G.retained_unique hp hq (inj G p q e)
  simpa only [card_image_of_injOn unique,card_powersetCard] using card_le_card h

private theorem orient_ends (e : Fin n × Fin n) :
    ends (Instance.orient e) = ends e := by
  rcases le_total e.1 e.2 with l|r
  · simp [ends,Instance.orient,min_eq_left l,max_eq_right l]
  simp only [ends,Instance.orient,min_eq_right r,max_eq_left r]
  exact pair_comm _ _

private theorem raw_label (p : Fin m) :
    label G p = {ends (G.edge (p,false)), ends (G.edge (p,true))} := by
  simp only [label,Instance.key,Instance.canonical,orient_ends,Instance.slot]
  split
  · rfl
  · exact pair_comm _ _

private theorem usable {p : Fin m}
    (mem : label G p ∈ ((univ : Finset (Fin n)).powersetCard 2).powersetCard 2) :
    G.usable p := by
  obtain ⟨sub,pair⟩ := mem_powersetCard.mp mem
  have a := sub (show ends (G.key p).1 ∈ label G p by simp [label])
  have b := sub (show ends (G.key p).2 ∈ label G p by simp [label])
  refine ⟨card_pair_eq_two_iff.mp (mem_powersetCard.mp a).2,
    card_pair_eq_two_iff.mp (mem_powersetCard.mp b).2,?_⟩
  exact fun h => card_pair_eq_two_iff.mp pair (congrArg ends h)

/-- If each ordered four-tuple occurs, every pair of two-element
subsets has one representative. The upper bound becomes an equality. -/
theorem complete (all : ∀ e f : Fin n × Fin n, ∃ p,
    G.edge (p,false) = e ∧ G.edge (p,true) = f) :
    G.retained.card = (n.choose 2).choose 2 := by
  apply le_antisymm ((retained_le G).trans
    (Nat.choose_le_choose 2 (Nat.choose_le_choose 2 G.active_le)))
  let S := ((univ : Finset (Fin n)).powersetCard 2).powersetCard 2
  have subset : S ⊆ G.retained.image (label G) := by
    intro x hx
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hx
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp c
    have ma := sub (show a ∈ ({a,b} : Finset _) by simp)
    have mb := sub (show b ∈ ({a,b} : Finset _) by simp)
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ma).2
    obtain ⟨w,z,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp mb).2
    obtain ⟨p,first,second⟩ := all (u,v) (w,z)
    have eq : label G p = {{u,v},{w,z}} := by
      rw [raw_label,first,second]
      rfl
    have ok := usable G (eq.symm ▸ hx : label G p ∈ S)
    refine mem_image.mpr ⟨_,G.representative_mem ok,?_⟩
    rw [← eq,label,G.key_representative]
    rfl
  simpa only [S,card_powersetCard,card_univ,Fintype.card_fin] using
    (card_le_card subset).trans card_image_le

/-- All four-tuples supply one graph family witnessing sharpness,
also for sizes where there are no usable pairs. -/
theorem sharp (n : ℕ) :
    ∃ H : Instance (Fin n) (Fin (n^4)), H.retained.card = (n.choose 2).choose 2 := by
  let names : ((Fin n × Fin n) × (Fin n × Fin n)) ≃ Fin (n^4) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      rw [show 4 = 2+2 by rfl,pow_add,pow_two])
  let H : Instance (Fin n) (Fin (n^4)) :=
    ⟨fun t => if t.2 then (names.symm t.1).2 else (names.symm t.1).1⟩
  refine ⟨H,complete H ?_⟩
  intro e f
  exact ⟨names (e,f),by simp [H]⟩

end GMP.Density
