import NR15.Flag.ReadChannel

/-! Bijection at the level of realizable columns between ordinary child
choices and the words charged by a side-star flag. There is no required
ordering of star identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H : Type} [Field F] [DecidableEq N] [Fintype N]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I}
  {t : List H} {r : List C} {m : ℕ} {e : Powers I}

structure Side (o : C → H) (stem : H → N) (v : C → N → F)
    (u : I → Probe F (N → F)) where
  head : H → I
  arm : C → I
  hub : ∀ i, u (head i) = (axis F (stem i),0)
  endAt : ∀ i, u (arm i) = (v i,0)

namespace Side
variable (s : Side o stem v u)
inductive Rows (s : Side o stem v u) : List H → List I → List C → Prop where
  | empty : Rows s [] [] []
  | skip {t : List H} {l : List I} {r : List C} (i : H) (p : Rows s t l r) : Rows s (i::t) l r
  | use {t : List H} {l : List I} {r : List C} (j : C) (p : Rows s t l r) :
    Rows s (o j::t) (s.head (o j)::s.arm j::l) (j::r)

variable {s} (a : s.Rows t l r)

include a
theorem Rows.plain : plain u l := by
  induction a with
  | empty => simp [Pf.plain]
  | skip _ _ ih => exact ih
  | use j _ ih =>
    intro i k
    rcases List.mem_cons.mp k with rfl|k
    · simp [s.hub]
    rcases List.mem_cons.mp k with rfl|k
    · simp [s.endAt]
    exact ih _ k

theorem Rows.word :
    Wedge.word F (Prod.fst ∘ u) l = (r.map (letter o stem v)).prod := by
  induction a with
  | empty => simp [Wedge.word]
  | skip _ _ ih => exact ih
  | use j _ ih =>
    rw [Wedge.word,Wedge.word,Function.comp_apply,Function.comp_apply,s.hub,s.endAt,
      List.map_cons,List.prod_cons,ih,← mul_assoc]
    rfl

theorem Rows.sublist : (r.map o).Sublist t := by
  induction a with
  | empty => exact .slnil
  | skip i _ ih => exact .cons _ ih
  | use _ _ ih => exact .cons_cons _ ih

theorem Rows.null : l = [] ↔ r = [] := by
  induction a <;> simp_all

omit a
variable [Fintype C]
def raw (s : Side o stem v u) (i : H) : Raw I :=
  ⟨s.head i,(univ.filter fun j => o j = i).image s.arm⟩

theorem Rows.pick (a : s.Rows t l r) :
    ∃ e, Pick (t.map s.raw) l r.length e := by
  induction a with
  | empty => exact ⟨_,.empty⟩
  | skip i _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.skip _ k⟩
  | use j _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.use _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩) k⟩

theorem rows_of_legal {s : Side o stem v u}
    (g : Choices (stars F (t.map s.raw)) l) : ∃ r, s.Rows t l r := by
  induction t generalizing l with
  | nil =>
    cases g
    exact ⟨_,.empty⟩
  | cons i t ih =>
    rw [List.map_cons,stars] at g
    cases g with
    | omitStar _ h =>
      obtain ⟨_,z⟩ := ih h
      exact ⟨_,.skip _ z⟩
    | take _ w h =>
      obtain ⟨j,b,rfl⟩ := mem_image.mp w
      obtain ⟨_,z⟩ := ih h
      obtain rfl := (mem_filter.mp b).2
      exact ⟨_,.use _ z⟩

theorem rows_of_set (s : Side o stem v u) {z : Finset C} (g : Set.InjOn o z)
    (unique : t.Nodup) (f : ∀ j ∈ z, o j ∈ t) :
    ∃ l r, s.Rows t l r ∧ r.toFinset = z := by
  induction t generalizing z with
  | nil =>
    have e : z = ∅ := eq_empty_of_forall_notMem fun i h => List.not_mem_nil (f i h)
    exact ⟨_,_,.empty,by simp [e]⟩
  | cons i t ih =>
    rw [List.nodup_cons] at unique
    by_cases w : ∃ j ∈ z, o j = i
    · obtain ⟨j,hj,rfl⟩ := w
      have h (k) (hk : k ∈ z.erase j) : o k ∈ t :=
        (List.mem_cons.mp (f k (mem_erase.mp hk).2)).resolve_left
          (fun e => (mem_erase.mp hk).1 (g (mem_erase.mp hk).2 hj e))
      have b : Set.InjOn o (z.erase j) := fun _ ha _ hb => g (mem_erase.mp ha).2 (mem_erase.mp hb).2
      obtain ⟨l,r,h,e⟩ := ih b unique.2 h
      exact ⟨_,_,.use j h,by rw [List.toFinset_cons,e,insert_erase hj]⟩
    obtain ⟨l,r,h,e⟩ := ih g unique.2 (fun j hj =>
      (List.mem_cons.mp (f j hj)).resolve_left fun y => w ⟨j,hj,y⟩)
    exact ⟨_,_,.skip _ h,e⟩

theorem launch (s : Side o stem v u) (t : List H) (g : t.Nodup) (all : ∀ i, i ∈ t)
    (a : Choice o) :
    ∃ (l : List I) (e : Powers I), Pick (t.map s.raw) l a.val.card e ∧ plain u l ∧
      Wedge.word F (Prod.fst ∘ u) l = product (letter o stem v) a := by
  obtain ⟨l,r,b,y⟩ := s.rows_of_set a.property g (fun _ _ => all _)
  have q := g.sublist b.sublist
  have d : fromList o r q = a := Subtype.ext y
  obtain ⟨e,m⟩ := b.pick
  refine ⟨l,e,?_,b.plain,?_⟩
  · rw [← y,List.toFinset_card_of_nodup (List.Nodup.of_map _ q)]
    exact m
  rw [b.word,← d,product_list]

theorem extract (g : t.Nodup) (p : Choices (stars F (t.map s.raw)) l) :
    plain u l ∧ ∃ a : Choice o, (l = [] ↔ a = choices o) ∧
      Wedge.word F (Prod.fst ∘ u) l = product (letter o stem v) a := by
  obtain ⟨r,h⟩ := rows_of_legal p
  have q := g.sublist h.sublist
  refine ⟨h.plain,fromList o r q,?_,?_⟩
  · rw [h.null]
    constructor
    · intro e
      apply Subtype.ext
      simp [fromList,choices,e]
    intro e
    have v : r.toFinset = ∅ := congrArg Subtype.val e
    simpa using v
  rw [h.word,product_list]

end Side
end NR15.Flag.Pf.Tag
