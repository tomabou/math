import NR15.Flag.OrderedPiece
import NR15.Tier.Step

/-! The physical combine, expressed in the ordered support API. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

variable [Fintype ↥T] {U : ↥T → Type}
  {group : ∀ i,U i → Finset D}
  {u : ∀ i,U i → Channel F N} {r : ∀ i,U i → ℕ}

def sum (group : ∀ i,U i → Finset D) (a : ∀ i,U i) :=
  univ.biUnion (fun i => group i (a i))

def all (Q : H → Tagged F N D) (T : Set H) := fun i : ↥T => Value Q i.val

def block (own : H → Set D) (T : Set H) := fun i : ↥T => take own i.val

def applyAt (P : Tagged F N D) (B : Finset D) (z : Channel F N) :=
  ∃ w b x, P B w b x z

def send (M : Channel F N →ₗ[F] Channel F N) (T : Set H) [Fintype ↥T]
    (t : ↥T → Channel F N) := M ((univ.toList.map t).prod)

theorem send_multi : Multi F (send M T) :=
  fun e => separate (e.comp M)

theorem collect {t : ↥T → Channel F N} {G : ↥T → Finset D}
    (h : ∀ i, Value Q i.val (G i) (t i)) :
    ∃ w b x, Use Q T (univ.biUnion G) w b x ((univ.toList.map t).prod) := by
  have aux (l : List ↥T) (d : l.Nodup) (Y : Set H) (s : ∀ i ∈ l, i.val ∈ Y) :
      ∃ w b x, Use Q Y (l.toFinset.biUnion G) w b x
        ((l.map t).prod) := by
    induction l generalizing Y with
    | nil =>
      simp only [List.toFinset_nil,biUnion_empty,List.map_nil,List.prod_nil]
      exact ⟨0,0,1,.empty Y⟩
    | cons i l ih =>
      obtain ⟨w,b,x,a⟩ := h i
      have k := s i (by simp)
      obtain ⟨m,e⟩ := List.nodup_cons.mp d
      have small : ∀ j ∈ l, j.val ∈ Y \ {i.val} := fun j p =>
        ⟨s j (List.mem_cons_of_mem _ p),fun q => m ((Subtype.ext q : j = i) ▸ p)⟩
      obtain ⟨w',b',x',a'⟩ := ih e _ small
      rw [List.toFinset_cons,biUnion_insert,List.map_cons,List.prod_cons]
      exact ⟨_,_,_,Use.take k a a'⟩
  have z := aux univ.toList (nodup_toList _) T (fun i _ => i.property)
  rwa [toList_toFinset] at z

variable (sound : Sound Q R stem) (acct : Account Q R pay own)
    (sub : T ⊆ R) (child : ∀ i, Catalog F (Value Q i.val) (u i) (group i) (r i))
    (step : Step Q T P M j)

include acct sub child in
theorem parts (a : ∀ i,U i) (j : ↥T) :
    block own T j (sum group a) = group j (a j) := by
  have l (i : ↥T) (d : D) (g : d ∈ group i (a i)) : d ∈ own i.val := by
    obtain ⟨_,_,_,_,y⟩ := (child i).actual (a i)
    exact (acct.price _ (sub i.prop) y).1 g

  ext d
  rw [block,take,mem_filter,sum,mem_biUnion]
  constructor
  · rintro ⟨⟨i,_,m⟩,p⟩
    by_cases q : i = j
    · subst i
      exact m
    exact (Set.disjoint_left.mp (acct.dis (sub i.prop) (sub j.prop)
      fun z => q (Subtype.ext z)) (l i d m) p).elim
  exact fun p => ⟨⟨_,mem_univ _,p⟩,l j d p⟩

include acct sub child sound step in
theorem merge :
    Merge (all Q T) group (block own T) (applyAt P) (sum group) (send M T) := by
  have d := parts acct sub child
  refine ⟨?_,?_,d,?_⟩
  · intro a
    choose t e using fun i => (child i).actual (a i)
    obtain ⟨_,_,_,z⟩ := collect e
    exact ⟨_,step.send z⟩
  · rintro B x ⟨_,_,_,y⟩
    obtain ⟨_,_,_,_,v,rfl⟩ := step.back y
    obtain ⟨t,e,f⟩ := unroll sound acct v univ.toList sub
      (fun i h => ⟨⟨i,h⟩,mem_toList.mpr (mem_univ _),rfl⟩) (nodup_toList _)
    exact ⟨t,fun i => e _ (mem_toList.mpr (mem_univ _)),congrArg M f⟩
  rintro a B x ⟨_,_,_,y⟩ z
  obtain ⟨_,_,_,_,v,rfl⟩ := step.back y
  have le (i : ↥T) : group i (a i) ⊆ block own T i B := by
    rw [← d a i]
    exact filter_subset_filter _ z.1
  refine ⟨le,?_⟩
  obtain ⟨k,h,m⟩ := exists_of_ssubset z
  obtain ⟨j,p,q⟩ := sits acct v sub _ h
  let i : ↥T := ⟨j,p⟩
  refine ⟨i,le i,fun b => m ?_⟩
  exact mem_biUnion.mpr ⟨i,mem_univ _,b (mem_filter.mpr ⟨h,q⟩)⟩

end NR15.Flag.Ordered
