import Rank2.Forest.Node

/-! A static bisection of the moving support and a dynamic partition
of the obligations. Width is additive across the resulting children. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Component Palette

variable {m n : ℕ} {B : Support m} {K I : Type} [Field K] {x y : Fin m → K}
    {N : Node m I}

def subsetMask (a : Finset (Fin m)) : Support m := fun i => decide (i ∈ a)

@[simp] theorem subset_size (a : Finset (Fin m)) : count (subsetMask a) = a.card := by
  unfold count
  have he : (Finset.univ.filter fun i => subsetMask a i) = a := by
    ext i
    simp [subsetMask]
  rw [he]

structure Split (B : Support m) where
  left : Support m
  right : Support m
  first : Inside left B
  last : Inside right B
  cover : Inside B (joint left right)
  size : count left + count right = count B
  half : count left = count B / 2

/-- Write the support once in increasing order. Recursive bisections use
subintervals of this same list, without re-inspecting other vertices. -/
def axesList (B : Support m) := (List.finRange m).filter B

theorem axes_nodup (B : Support m) : (axesList B).Nodup :=
  (List.nodup_finRange m).filter _

theorem axes_mem (B : Support m) (i : Fin m) : i ∈ axesList B ↔ B i = true := by
  simp [axesList]

theorem axes_length (B : Support m) : (axesList B).length = count B := by
  have he : (axesList B).toFinset = Finset.univ.filter (fun i => B i = true) := by
    ext i
    simp [axes_mem]
  rw [← List.toFinset_card_of_nodup (axes_nodup B),he]
  rfl

def bisect (B : Support m) : Split B where
  left := subsetMask ((axesList B).take (count B/2)).toFinset
  right := subsetMask ((axesList B).drop (count B/2)).toFinset
  first := by
    intro i hi
    exact (axes_mem _ i).mp (List.mem_of_mem_take (List.mem_toFinset.mp
      (show i ∈ ((axesList B).take (count B/2)).toFinset from of_decide_eq_true hi)))
  last := by
    intro i hi
    exact (axes_mem _ i).mp (List.mem_of_mem_drop (List.mem_toFinset.mp
      (show i ∈ ((axesList B).drop (count B/2)).toFinset from of_decide_eq_true hi)))
  cover := by
    intro i hi
    apply (joint_apply ..).mpr
    have hh := (axes_mem B i).mpr hi
    rw [← List.take_append_drop (count B/2) (axesList B),List.mem_append] at hh
    simpa [subsetMask] using hh
  size := by
    rw [subset_size,subset_size,List.toFinset_card_of_nodup (axes_nodup B).take,
      List.toFinset_card_of_nodup (axes_nodup B).drop,List.length_take,List.length_drop,
      axes_length]
    omega
  half := by
    rw [subset_size,List.toFinset_card_of_nodup (axes_nodup B).take,
      List.length_take,axes_length,min_eq_left (Nat.div_le_self _ _)]

theorem splittable (B : Support m) : Nonempty (Split B) := ⟨bisect B⟩

theorem preserveList {l l' : List (Fin m)} (hl : List.Sublist l' l) (hn : l.Nodup) :
    l.filter (subsetMask l'.toFinset) = l' := by
  induction hl with
  | slnil => rfl
  | @cons l' l i hs ih =>
    have hm : i ∉ l' := fun hi => (List.nodup_cons.mp hn).1 (hs.subset hi)
    rw [List.filter_cons,ite_eq_right (by simp [subsetMask,hm])]
    exact ih (List.nodup_cons.mp hn).2
  | @cons_cons l' l i hs ih =>
    rw [List.filter_cons,ite_eq_left (by simp [subsetMask])]
    congr 1
    refine Eq.trans ?_ (ih (List.nodup_cons.mp hn).2)
    apply List.filter_congr
    intro j hj
    have hji : j ≠ i := fun h => (List.nodup_cons.mp hn).1 (h ▸ hj)
    simp [subsetMask,hji]

theorem halves_are_slices (B : Support m) :
    axesList (bisect B).left = (axesList B).take (count B/2) ∧
    axesList (bisect B).right = (axesList B).drop (count B/2) := by
  have hs : List.Sublist (axesList B) (List.finRange m) := List.filter_sublist
  exact ⟨preserveList ((List.take_sublist _ _).trans hs) (List.nodup_finRange _),
    preserveList ((List.drop_sublist _ _).trans hs) (List.nodup_finRange _)⟩

theorem Split.halves (D : Split B) (h : count B ≤ 2^(n+1)) :
    count D.left ≤ 2^n ∧ count D.right ≤ 2^n := by
  have := D.size
  have := D.half
  rw [pow_succ] at h
  omega

theorem Split.same_right (D : Split B) (h : Within B x y) (t : Fin (count D.left) → K) :
    Within D.right (patch x (points D.left) t) (patch y (points D.left) t) := by
  intro i hi
  by_cases he : i ∈ Set.range (points D.left)
  · obtain ⟨j,rfl⟩ := he
    rw [patch_site,patch_site]
  · rw [patch_off he,patch_off he]
    apply h i
    apply Bool.eq_false_iff.mpr
    intro hh
    have hr := (joint_apply ..).mp (D.cover _ hh)
    exact he ((points_cover D.left i).mp (hr.resolve_right (Bool.eq_false_iff.mp hi)))

def Node.left (N : Node m I) (f : I → Bool) : Node m {i // f i = true} :=
  ⟨(bisect N.axes).left,fun i => N.edge i⟩

def Node.right (N : Node m I) (f : I → Bool) : Node m {i // ¬f i = true} :=
  ⟨(bisect N.axes).right,fun i => N.edge i⟩

variable [Fintype I]

theorem Node.left_in (N : Node m I) (f : I → Bool) : Inside (N.left f).area N.area :=
  Node.inside ((bisect N.axes).first.trans N.ax) (fun _ => N.inc _)

theorem Node.right_in (N : Node m I) (f : I → Bool) : Inside (N.right f).area N.area :=
  Node.inside ((bisect N.axes).last.trans N.ax) (fun _ => N.inc _)

theorem sizes (f : I → Bool) :
    Fintype.card {i // f i = true} + Fintype.card {i // ¬f i = true} = Fintype.card I := by
  rw [Fintype.card_subtype_compl (fun i => f i = true)]
  exact Nat.add_sub_of_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

theorem Node.mass_split (N : Node m I) (f : I → Bool) :
    (N.left f).mass + (N.right f).mass = N.mass := by
  simp only [Node.mass,Node.left,Node.right]
  have := (bisect N.axes).size
  have := sizes f
  omega

end Rank2.Forest.Secant

