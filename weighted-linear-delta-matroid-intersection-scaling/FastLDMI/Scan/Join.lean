import FastLDMI.Scan.Reform

/-!
# Merging two active groups

Only the later parent is lost. The kept parent is therefore early
enough for every previously confirmed direction in both groups.
-/
open Finset Matrix
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {i j k : V}

structure MayJoin (s : State V K) (M : Model D) (x y : V) : Prop where
  active : s.active y
  diff : s.tag x ≠ s.tag y
  hot : M.hot x
  link : M.near x y
  time : s.born y ≤ s.born x

def merge (s : State V K) (x y : V) := s.join (s.tag x) (s.tag y)

namespace Valid
variable (h : s.Valid M) {x y : V} (p : s.MayJoin M x y)
include h p in
theorem merge : (s.merge x y).Valid M := by
  let f := fun j => if s.tag j = s.tag x then s.tag y else s.tag j
  let g := fun j => if j = s.tag y then Kind.full else s.kind j
  have cy : f (s.tag y) = s.tag y := by simp [f,h.shape.fix]
  have keep (i : V) : f i = s.tag i ∨ s.tag i = s.tag x ∧ f i = s.tag y := by
    unfold f; split; exact .inr ⟨by assumption,rfl⟩; exact .inl rfl
  have unchanged (i : V) (e : f i ≠ s.tag y) : f i = s.tag i ∧ g (f i) = s.mode i := by
    have z := (keep i).resolve_right fun b => e b.2
    exact ⟨z,(if_neg e).trans (congrArg s.kind z)⟩
  have r : s.Reform M f g := by
    constructor
    · intro i j eq; simp only [f,eq]
    · intro i
      by_cases e : s.tag i = s.tag x
      · rw [show f i = s.tag y from if_pos e,cy]
      · simp [f,e,h.shape.fix]
    · intro i e
      have n : f i ≠ s.tag y := by intro z; simp [z,g] at e
      rw [(unchanged _ n).2] at e
      rw [(unchanged _ n).1]; exact h.shape.off e
    · intro i e
      have n : f i ≠ s.tag y := by intro z; simp [z,g] at e
      rw [(unchanged _ n).2] at e
      rw [(unchanged _ n).1]; exact h.shape.pin e
    · intro i e
      have n : f i ≠ s.tag y := by intro z; simp [z,g] at e
      rw [(unchanged _ n).2] at e
      rw [(unchanged _ n).1]; exact h.shape.alone e
    · intro i z
      by_cases e : f i = s.tag y
      · exact if_pos e
      · rw [(unchanged _ e).2,z]
    · intro i j e
      rcases keep i with a|⟨d,a⟩ <;> rcases keep j with b|⟨u,b⟩ <;> rw [a,b] at e
      · exact h.linked e
      · exact h.facts.trans (h.linked e) (h.facts.trans (h.facts.symm p.link)
          (h.linked u.symm))
      · exact h.facts.trans (h.linked d) (h.facts.trans p.link (h.linked e))
      · exact h.linked (d.trans u.symm)
    · intro i e
      rcases keep i with a|⟨d,_⟩
      · rw [a] at e
        by_cases eq : s.tag i = s.tag y
        · exact h.facts.heat (h.facts.trans p.link (h.linked eq.symm)) p.hot
        · rw [show g (s.tag i) = s.kind (s.tag i) from if_neg eq] at e
          exact h.live e
      · exact h.facts.heat (h.linked d.symm) p.hot
    · intro i e
      by_cases eq : f i = s.tag y
      · rw [eq]; exact h.awake p.active
      · rw [(unchanged _ eq).2] at e
        rw [(unchanged _ eq).1]; exact h.awake e
    · intro i e
      change (g (f i) = .pin ∧ D.hub i = i) ∨ (g (f i) = .full ∧ f i ≠ i)
      by_cases eq : f i = s.tag y
      · right
        refine ⟨if_pos eq,?_⟩
        intro bad
        rw [eq] at bad
        subst i
        exact e.ne h.shape (h.shape.fix y)
      · rw [(unchanged _ eq).2,(unchanged _ eq).1]
        exact e
    · intro i _
      rcases keep i with a|⟨d,a⟩
      · rw [a]; exact le_rfl
      · rw [a,(has_tag d).2.2]; exact p.time
  exact h.reform r

end Valid

omit [Fintype V] [Field K] in
theorem merge_off {x y : V} (e : (s.merge x y).mode i = .off) : s.mode i = .off := by
  simp only [mode,merge,join] at e ⊢
  split at e
  · simp at e
  · split at * <;> simp_all

omit [Field K] in
theorem merge_fuel {x y : V} (d : s.tag x ≠ s.tag y) : (s.merge x y).fuel < s.fuel := by
  have r : (s.merge x y).groups ⊂ s.groups := by
    constructor
    · rintro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      simp only [merge,join]
      split
      · exact mem_image_of_mem _ (mem_univ y)
      · exact mem_image_of_mem _ (mem_univ i)
    · intro bad
      obtain ⟨i,_,e⟩ := mem_image.mp (bad (show s.tag x ∈ s.groups from
        mem_image_of_mem _ (mem_univ x)))
      simp only [merge,join] at e
      split at e
      · exact d e.symm
      · contradiction
  refine fuel_shrink Subset.rfl ?_ (card_lt_card r).le (.inr (.inr (card_lt_card r)))
  intro i e
  exact mem_filter.mpr ⟨mem_univ _,merge_off (mem_filter.mp e).2⟩

end FastLDMI.Scan.State
