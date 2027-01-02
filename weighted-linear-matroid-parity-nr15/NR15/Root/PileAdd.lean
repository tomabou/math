import NR15.Root.PileOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
variable {F : Type} [Field F] [DecidableEq F] {X : Type}
  {i j k a b t l m n : ℕ} {Y Z : Cards F} {B C : Gate.Board}
  {T U V W : Finset ℕ} {g : ℕ → ℕ} {s q : Stack}

variable {d : Deck}

variable (w : Stored d g T)
include w

theorem Stored.absent : (d.2 k).1 = 0 ↔ k ∉ T.image g := by
  rw [(w.members k).list.2,card_eq_zero,group_empty]

theorem Stored.add (a : ∀ j ∈ T, j < i) (h : ∀ j ∈ T, g j ≤ g i) :
    Stored (put d (g i) i) g (insert i T) := by
  constructor
  · rw [image_insert]
    unfold put; dsimp only
    split
    next p =>
      have t := w.absent.mp p
      apply w.names.more
      intro j u
      obtain ⟨k,b,rfl⟩ := mem_image.mp u
      exact lt_of_le_of_ne (h _ b) (fun z => t (mem_image.mpr ⟨k,b,z⟩))
    next p =>
      rw [insert_eq_of_mem (by_contra fun v => p (w.absent.mpr v))]
      exact w.names
  intro k
  rw [members_insert]
  unfold put;dsimp only
  by_cases y : k = g i
  · rw [y,store_same,ite_eq_left rfl]
    exact (w.members _).more fun _ u => a _ (in_group.mp u).1
  rw [store_other _ _ y,ite_eq_right (Ne.symm y)]
  exact w.members _

theorem Stored.rename {g' : ℕ → ℕ} (h : ∀ i ∈ T, g' i = g i) :
    Stored d g' T := by
  refine ⟨by rw [image_congr h]; exact w.names,?_⟩
  intro k
  rw [group,filter_congr (show ∀ i ∈ T, g' i = k ↔ g i = k by
    intro i d;rw [h i d])]
  exact w.members _

omit w in
def pop (d : Deck) : Deck :=
  (d.1.pop,store d.2 d.1.top Stack.zero)

omit w in
def last (d : Deck) : Stack := d.2 d.1.top

theorem Stored.last_pos (u : 0 < d.1.1) : 0 < (last d).1 :=
  Nat.pos_of_ne_zero fun n => w.absent.mp n (w.names.last u).1

theorem Stored.pop (u : 0 < d.1.1) :
    Stored (Pile.pop d) g (T \ group g T d.1.top) := by
  constructor
  · have h : (T \ group g T d.1.top).image g = (T.image g).erase d.1.top := by
      ext k
      rw [mem_image,mem_erase,mem_image]
      constructor
      · rintro ⟨i,a,rfl⟩
        obtain ⟨p,q⟩ := mem_sdiff.mp a
        exact ⟨fun y => q (in_group.mpr ⟨p,y⟩),i,p,rfl⟩
      rintro ⟨y,i,a,rfl⟩
      exact ⟨i,mem_sdiff.mpr ⟨a,fun z => y (in_group.mp z).2⟩,rfl⟩
    rw [h];exact w.names.drop u
  intro k
  unfold Pile.pop; dsimp only
  by_cases y : k = d.1.top
  · rw [y,store_same,show group g (T \ group g T d.1.top) d.1.top = ∅ by
      ext; simp only [in_group,mem_sdiff,notMem_empty];tauto]
    exact zero
  rw [store_other _ _ y,show group g (T \ group g T d.1.top) k = group g T k by
    ext i
    simp only [in_group,mem_sdiff]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,fun p => y (a.2.symm.trans p.2)⟩,a.2⟩⟩]
  exact w.members k

end NR15.Root.Pile
