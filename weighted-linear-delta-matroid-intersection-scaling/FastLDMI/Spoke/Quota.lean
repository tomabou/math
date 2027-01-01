import FastLDMI.Scan.Code.Result

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

/-! The longest star can have many arms. Only changes of partition,
first activations and confirmations outside that star are charged
for scanning the complete table of vertices. -/

structure Fan (D : Data V K) (H : Finset V) : Prop where
  together : ∀ i ∈ H, ∀ j ∈ H, D.hub i = D.hub j
  empty : ∀ i ∈ H, ∀ j ∈ H, D.B i j = 0

def quota (D : Data V K) (H : Finset V) (s : State V K) :=
  (s.todo \ H).card + (s.asleep.image D.hub).card + s.groups.card

theorem Fan.bound (e : Fan D H) : (univ.image D.hub).card ≤ (Hᶜ).card+1 := by
  have w : (H.image D.hub).card ≤ 1 := card_le_one.mpr (by
    intro x u y v
    obtain ⟨i,p,rfl⟩ := mem_image.mp u
    obtain ⟨j,q,rfl⟩ := mem_image.mp v
    exact e.together _ p _ q)
  have j : (univ : Finset V) = Hᶜ ∪ H := by ext;simp;tauto
  rw [j,image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le w)

theorem quota_bound (w : s.Valid M) (e : Fan D H) :
    quota D H s ≤ 3*(Hᶜ.card+1) := by
  have a := card_le_card (show s.todo \ H ⊆ Hᶜ from
    fun i n => mem_compl.mpr (mem_sdiff.mp n).2)
  have b := (card_le_card (image_subset_image (f := D.hub) (subset_univ s.asleep))).trans e.bound
  have c : s.groups.card ≤ Hᶜ.card+1 := by
    have t : s.groups ⊆ (univ.image D.hub).image s.tag := by
      intro x n
      obtain ⟨i,_,rfl⟩ := mem_image.mp n
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ _),w.shape.star i⟩
    exact (card_le_card t).trans (card_image_le.trans e.bound)
  unfold quota;omega

theorem shrink (u : t.Valid M) (l : t.asleep ⊆ s.asleep)
    (q : t.groups.card ≤ s.groups.card) (e : t.todo = s.todo) (b : t.fuel < s.fuel) :
    quota D H t < quota D H s := by
  have j := image_subset_image (f := D.hub) l
  have k := card_le_card j
  unfold quota
  rw [e]
  by_contra! x
  have y : s.asleep.image D.hub = t.asleep.image D.hub :=
    (eq_of_subset_of_card_le j (by omega)).symm
  have z : s.asleep ⊆ t.asleep := by
    intro i a
    obtain ⟨j,m,p⟩ := mem_image.mp (y ▸ mem_image_of_mem D.hub a :
      D.hub i ∈ t.asleep.image D.hub)
    exact mem_filter.mpr ⟨mem_univ _,(has_tag (u.star_tag p)).1.symm.trans
      (mem_filter.mp m).2⟩
  unfold fuel at b;rw [e] at b
  have := card_le_card z
  omega

theorem wake_smaller (w : s.Valid M) (x : s.starts i) :
    quota D H (s.wake D i) < quota D H s := by
  apply shrink (s := s) (w.wake x) _ _ rfl (w.wake_fuel x)
  · intro j e
    exact mem_filter.mpr ⟨mem_univ _,w.wake_live x (mem_filter.mp e).2⟩
  have g : (s.wake D i).groups ⊆ s.groups.image (s.wake D i).tag := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s.tag j,mem_image_of_mem _ (mem_univ j),
      (w.wake_tag x).mpr (w.shape.fix _)⟩
  exact (card_le_card g).trans card_image_le


end
end FastLDMI.Spoke
