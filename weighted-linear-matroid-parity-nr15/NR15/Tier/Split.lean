import NR15.Tier.Cleared

/-! Splitting the choice of the heavy child from the remaining stars.
The candidate indices at each invocation may be independently numbered. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree.Heavy
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Module Finset Supplement
variable {F I C H S Y : Type} [Field F] [DecidableEq I]
  {o : C → H} {p : H} {s : S → C} {y : Y → C}

structure Split (o : C → H) (p : H) (s : S → C) (y : Y → C) : Prop where
  small : ∀ i, o (s i) ≠ p
  large : ∀ i, o (y i) = p
  inj : Function.Injective s
  full : ∀ i, i ∈ Set.range s ∨ i ∈ Set.range y

namespace Split
variable (g : Split o p s y)
include g
open scoped Classical

def attachSide (t : Choice (o ∘ s)) : Choice o :=
  ⟨t.val.image s,by
    intro i a j b e
    obtain ⟨i,m,rfl⟩ := mem_image.mp a
    obtain ⟨j,n,rfl⟩ := mem_image.mp b
    exact congrArg s (t.property m n e)⟩

theorem sides (t : Choice (o ∘ s)) (i : C) (m : i ∈ (attachSide t).val) :
    o i ≠ p := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact g.small j

theorem fresh (t : Choice (o ∘ s)) (i : Y) : y i ∉ (attachSide t).val :=
  fun m => g.sides t _ m (g.large i)

def join : Option Y × Choice (o ∘ s) → Choice o
  | (none,t) => attachSide t
  | (some i,t) => ⟨insert (y i) (attachSide t).val,by
      intro j a k b e
      rcases mem_insert.mp a with rfl|m <;> rcases mem_insert.mp b with rfl|n
      · rfl
      · exact False.elim (g.sides t _ n (e.symm.trans (g.large i)))
      · exact False.elim (g.sides t _ m (e.trans (g.large i)))
      exact (attachSide t).property m n e⟩

theorem onto [Finite S] : Function.Surjective g.join := by
  let := Fintype.ofFinite S
  intro a
  let t : Choice (o ∘ s) := ⟨univ.filter (fun i => s i ∈ a.val),by
    intro i m j n e
    exact g.inj (a.property (mem_filter.mp m).2 (mem_filter.mp n).2 e)⟩
  have m (i : C) : i ∈ (attachSide t).val ↔ i ∈ a.val ∧ o i ≠ p := by
    constructor
    · intro h
      refine ⟨?_,g.sides t i h⟩
      obtain ⟨j,u,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp u).2
    · rintro ⟨h,n⟩
      rcases g.full i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      exact False.elim (n (g.large j))
  by_cases b : ∃ i ∈ a.val, o i = p
  · obtain ⟨i,u,h⟩ := b
    obtain ⟨j,rfl⟩ := (g.full i).resolve_left fun ⟨i,e⟩ =>
      g.small i ((congrArg o e).trans h)
    refine ⟨(some j,t),Subtype.ext ?_⟩
    ext z
    change z ∈ insert (y j) (attachSide t).val ↔ _
    rw [mem_insert,m]
    constructor
    · rintro (rfl|⟨u,_⟩)
      · exact u
      · exact u
    intro w
    by_cases eq : o z = p
    · exact Or.inl (a.property w u (eq.trans h.symm))
    exact Or.inr ⟨w,eq⟩
  refine ⟨(none,t),Subtype.ext ?_⟩
  ext i
  exact (m i).trans ⟨And.left,fun n => ⟨n,fun h => b ⟨i,n,h⟩⟩⟩

theorem price (r : C → ℤ) :
    amount r ∘ g.join = score (gain (r ∘ y)) (amount (r ∘ s)) := by
  funext ⟨i,t⟩
  have e : amount r (attachSide t) = amount (r ∘ s) t :=
    Finset.sum_image g.inj.injOn
  cases i with
  | none => rw [Function.comp_apply,join,e,score,gain,zero_add]
  | some i =>
    rw [Function.comp_apply,join,amount,Finset.sum_insert (g.fresh t i)]
    exact congrArg (r (y i) + ·) e

variable (stem : H → I) (v : C → I → F)

omit g in
theorem side_word (t : Choice (o ∘ s)) :
    product (letter o stem v) (attachSide t) =
    product (letter (o ∘ s) stem (v ∘ s)) t := by
  let l := t.val.toList.map s
  have h : (l.map o).Nodup := by
    rw [show l = _ from rfl,List.map_map]
    exact choice_nodup t
  rw [show attachSide t = fromList o l h by
    apply Subtype.ext
    ext j; simp [fromList,attachSide,l]]
  rw [product_list]
  unfold l
  rw [List.map_map]
  rfl

theorem joint_word (t : Choice (o ∘ s)) (i : Y) :
    product (letter o stem v) (g.join (some i,t)) =
    spoke F (stem p) (v (y i)) * product (letter (o ∘ s) stem (v ∘ s)) t := by
  let l := y i :: (attachSide t).val.toList
  have h : (l.map o).Nodup := by
    rw [show l = _ from rfl,List.map_cons,List.nodup_cons,g.large]
    refine ⟨?_,choice_nodup _⟩
    rintro e
    obtain ⟨j,m,n⟩ := List.mem_map.mp e
    exact g.sides _ j (mem_toList.mp m) n
  rw [show g.join (some i,t) = fromList o l h by
    apply Subtype.ext
    simp [fromList,join,l]]
  rw [product_list,← side_word]
  unfold l
  rw [List.map_cons,List.prod_cons,letter,g.large]
  rfl

theorem result (A : Form F (I → F)) (d : Dual F (I → F)) :
    responseOn A d (letter o stem v) ∘ g.join =
      outcome (responseOn A d (letter (o ∘ s) stem (v ∘ s))) (v ∘ y)
        (update A d (stem p) ∘ product (letter (o ∘ s) stem (v ∘ s))) := by
  funext ⟨i,t⟩
  cases i with
  | none =>
    rw [Function.comp_apply,responseOn,Function.comp_apply,join,side_word];rfl
  | some i =>
    rw [Function.comp_apply,responseOn,Function.comp_apply,g.joint_word];rfl

end Split
end NR15.Tier.Tree.Heavy
