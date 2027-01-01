import FastLDMI.ReductionPairs
import FastLDMI.Core.Physical
import LDMI.Reindex

/-!
# Static padding and the unit-leaf matrix

For every old vertex i, make two mandatory slots. If i is a representative,
they carry i and its mate. If i is compulsory, only the first carries i. All
remaining slots use the strict staircase block. The number of dummy slots is
even because the compulsory set is even. Joining one optional leaf to each
mandatory slot implements deletion in the original matrix.
-/

namespace FastLDMI.Reduction.Padding
open LDMI Finset Sum

variable {V U K : Type} [DecidableEq V] [Fintype V] [Field K]
variable {f : Frame V} {o : V → ℕ} {d : Finset V}
variable {P : Problem V K ℚ} {k : V ⊕ V → ℕ}

def src (o : V → ℕ) (f : Frame V) : V ⊕ V → V ⊕ (V ⊕ V)
  | .inl i => if i ∈ reps o f ∪ f.req then .inl i else .inr (.inl i)
  | .inr i => if i ∈ reps o f then .inl (f.mate i) else .inr (.inr i)

def remaining (d : Finset V) := (univ \ d).disjSum (univ \ d)

def pad (o : V → ℕ) (k : V ⊕ V → ℕ) (P : Problem V K ℚ) : Mat (V ⊕ V) K :=
  fun i j => blocks P.M (stair k) (src o P.f i) (src o P.f j)

omit [Fintype V] in
theorem src_injective (h : f.Ok) : Function.Injective (src o f) := by
  have hum {i : V} (hi : i ∈ reps o f) : f.mate i ∉ reps o f ∪ f.req := by
    intro hu
    rcases mem_union.mp hu with r | r
    · exact mate_out h hi r
    · exact disjoint_left.mp h.sep (h.paired.mem (reps_sub hi)) r
  rintro (i | i) (j | j) e <;> simp only [src] at e
  · split at e <;> split at e <;> simp_all
  · split at e <;> split at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    subst i
    exact (hum ‹_ ∈ reps o f› ‹_ ∈ reps o f ∪ f.req›).elim
  · split at e <;> split at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    subst j
    exact (hum ‹_ ∈ reps o f› ‹_ ∈ reps o f ∪ f.req›).elim
  · split at e <;> split at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    · exact congrArg Sum.inr (h.inv.injective e)
    · exact congrArg Sum.inr e

theorem src_left (h : f.Ok) (hd : d ⊆ reps o f) :
    ((remaining d).image (src o f)).toLeft = f.req ∪ selected o f d := by
  have req_out {i : V} (hi : i ∈ f.req) : i ∉ d :=
    fun hid => disjoint_left.mp h.sep (reps_sub (hd hid)) hi
  ext i
  rw [mem_toLeft, mem_image, mem_union, selected, endpoints, mem_union, mem_image]
  constructor
  · rintro ⟨j | j, hj, e⟩
    · simp only [src] at e
      split at e
      next h =>
        cases e
        exact (mem_union.mp h).elim
          (fun hj' => .inr (.inl (mem_sdiff.mpr ⟨hj', by simpa [remaining] using hj⟩))) Or.inl
      contradiction
    · simp only [src] at e
      split at e
      next h =>
        exact .inr (.inr ⟨j, mem_sdiff.mpr ⟨h, by simpa [remaining] using hj⟩, inl.inj e⟩)
      contradiction
  · rintro (hr | ha | ⟨j, hj, rfl⟩)
    · exact ⟨inl i, by simp [remaining, req_out hr], by simp [src,hr]⟩
    · obtain ⟨rep, out⟩ := mem_sdiff.mp ha
      exact ⟨inl i, by simp [remaining, out], by simp [src,rep]⟩
    · obtain ⟨rep, out⟩ := mem_sdiff.mp hj
      exact ⟨inr j, by simp [remaining, out], by simp [src,rep]⟩

theorem src_right_even (h : f.Ok) (he : f.req.card % 2 = 0) (hd : d ⊆ reps o f) :
    ((remaining d).image (src o f)).toRight.card % 2 = 0 := by
  let s := (remaining d).image (src o f)
  have sum : s.toLeft.card + s.toRight.card = s.card := by
    rw [← card_disjSum, toLeft_disjSum_toRight]
  have eq := card_image_of_injective (remaining d) (src_injective (o := o) h)
  have sel := endpoints_choose h (sdiff_subset : reps o f \ d ⊆ _)
  have even : (selected o f d).card % 2 = 0 := sel.2.even
  have dis : Disjoint f.req (selected o f d) := h.sep.symm.mono_right sel.1
  unfold s at sum
  rw [src_left h hd, card_union_of_disjoint dis, eq, remaining, card_disjSum] at sum
  unfold remaining
  omega

omit [Fintype V] in
theorem alt_pad (h : P.Good) : Alt (pad o k P) := by
  have a := h.alt.blocks (alt_stair k)
  exact ⟨fun i => a.diag _, fun i j => a.skew _ _⟩

theorem regular_pad (h : P.Good) (he : P.f.req.card % 2 = 0)
    (hk : Function.Injective k) (hd : d ⊆ reps o P.f) :
    Reg (pad o k P) (remaining d) ↔ P.Feasible (selected o P.f d) := by
  let s := (remaining d).image (src o P.f)
  have e : Reg (blocks P.M (stair k)) s ↔ Reg (pad o k P) (remaining d) :=
    reg_image (src_injective h.frame) fun _ _ _ _ => rfl
  have eq : s.toLeft = P.f.req ∪ selected o P.f d := src_left h.frame hd
  have r : Reg (stair (K := K) k) s.toRight :=
    (reg_stair hk _).mpr (src_right_even h.frame he hd)
  have sel : P.Choice (selected o P.f d) :=
    endpoints_choose h.frame (sdiff_subset : reps o P.f \ d ⊆ _)
  rw [← e, ← toLeft_disjSum_toRight (u := s), reg_sum h.alt (alt_stair k),
      and_iff_left r, eq, Problem.Feasible, and_iff_right sel]

section Pendants
variable [DecidableEq U] [Fintype U] {A : Mat U K}

/-- The optional rows have zero mutual contacts. Each has a unique nonzero
contact, with its corresponding mandatory vertex. -/
def attach (A : Mat U K) : Mat (U ⊕ U) K
  | .inl i, .inl j => A i j
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | .inr _, .inr _ => 0

omit [Fintype U] in
theorem alt_attach (h : Alt A) : Alt (attach A) := by
  constructor
  · rintro (i|i) <;> simp [attach, h.diag]
  · rintro (i|i) (j|j)
    · exact h.skew _ _
    · by_cases e : i = j <;> simp [attach, e, Ne.symm]
    · by_cases e : i = j <;> simp [attach, e, Ne.symm]
    · simp [attach]

theorem regular_attach (h : Alt A) (s t : Finset U) (sub : t ⊆ s) :
    Reg (attach A) (s.disjSum t) ↔ Reg A (s \ t) := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    rw [sdiff_empty, show s.disjSum (∅ : Finset U) = s.image (inl (β := U))
      by ext i; cases i <;> simp]
    exact reg_image inl_injective fun _ _ _ _ => rfl
  | @insert i t hi ih =>
    have hin := sub (mem_insert_self ..)
    let z := s.disjSum (insert i t)
    have l : inr i ∈ z := by simp [z]
    have r : inl i ∈ z := by simp [z,hin]
    have edge : Edge (attach A) (inr i) (inl i) := by simp [Edge,attach]
    have uniq : ∀ j ∈ z, Edge (attach A) (inr i) j → j = inl i := by
      rintro (j|j) _ e
      · by_cases ej : i = j
        · exact congrArg inl ej.symm
        · simp [Edge, attach, ej] at e
      · simp [Edge, attach] at e
    have cut : z \ {inr i, inl i} = (s.erase i).disjSum t := by
      ext j
      cases j <;> simp [z] <;> grind
    rw [reg_leaf (alt_attach h) l r edge uniq, cut, ih (s.erase i) (by grind),
      show s.erase i \ t = s \ insert i t by ext; grind]

end Pendants
end FastLDMI.Reduction.Padding
