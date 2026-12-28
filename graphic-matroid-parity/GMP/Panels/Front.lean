import UMP.RootProfile
import Mathlib.Algebra.Field.ZMod

/-!
# Pending rows and certified colors

A pending row can have zero formal direction. Its certificate is a numerical
statement about the previous pending rows. These declarations deliberately
do not require an exact test for liveness. The fresh-variable semantics and
the four-row pivot law come from the pinned UMP dependency.
-/

namespace GMP.Panels

open UMP.Root UMP.Profile UMP.Root.UnitStep Finset

abbrev Bit := ZMod 2

variable {R J X K : Type} [Field K]

/-- The program keeps a mask and a color name at every position. -/
structure Front (R : Type) where
  keep : R → Bool
  tint : R → R

namespace Front

variable {s s' t : Front R}

/-- The lower registry may shrink and its color partition may coarsen. -/
structure Refines (s t : Front R) : Prop where
  kept : ∀ i, t.keep i = true → s.keep i = true
  same : ∀ i j, s.tint i = s.tint j → t.tint i = t.tint j

theorem Refines.refl (s : Front R) : s.Refines s :=
  ⟨fun _ h => h,fun _ _ h => h⟩

theorem Refines.trans (h : s.Refines t) (g : t.Refines s') : s.Refines s' :=
  ⟨fun i hi => h.kept i (g.kept i hi),fun i j hij => g.same i j (h.same i j hij)⟩

/-- An attempted comparison. Rejected queries have no recursive cost. -/
def Request (s : Front R) (i j : R) : Prop :=
  s.keep i = true ∧ s.keep j = true ∧ s.tint i ≠ s.tint j

instance [DecidableEq R] (s : Front R) (i j : R) : Decidable (s.Request i j) := by
  unfold Request
  infer_instance

/-- Semantic condition for the current formal row vectors. -/
structure Valid (s : Front R) (v : R → X → K) : Prop where
  live : ∀ i, v i ≠ 0 → s.keep i = true
  parallel : ∀ i j, s.keep i = true → s.keep j = true →
    s.tint i = s.tint j → Parallel (v i) (v j)

theorem Valid.request {v : R → X → K} (h : s.Valid v) {i j : R}
    (hij : Independent (v i) (v j)) : s.Request i j := by
  have hi := h.live i (liveLeft hij)
  have hj := h.live j (liveLeft (swap hij))
  exact ⟨hi,hj,fun eq => (independent_iff _ _).mp hij (h.parallel i j hi hj eq)⟩

/-- At the source level the exact unit directions need no indeterminates. -/
def initial (a : R → Bool) : Front R := ⟨a,id⟩

theorem initial_valid [DecidableEq R] (a : R → Bool) (K : Type) [Field K] :
    (initial a).Valid (source K a) := by
  refine ⟨fun i h => (source_live K a i).mp h,?_⟩
  intro i j _ _ eq
  change i = j at eq
  subst j
  exact fun _ _ => mul_comm _ _

/-- Numerical agreement on the pending set only. -/
def Agree (s : Front R) (c d : R → Bit) : Prop :=
  ∀ i, s.keep i = true → c i = d i

/-- Numerical support is confined to a lower color, possibly empty. -/
def On (s : Front R) (c : R → Bit) (D : R) : Prop :=
  ∀ i, s.keep i = true → c i ≠ 0 → s.tint i = D

def Empty (s : Front R) (c : R → Bit) : Prop :=
  ∀ i, s.keep i = true → c i = 0

def Hit (s : Front R) (c : R → Bit) : Prop :=
  ∃ i, s.keep i = true ∧ c i ≠ 0

variable {c d e : R → Bit} {D : R}

theorem Agree.refl (s : Front R) (c : R → Bit) : s.Agree c c := fun _ _ => rfl

theorem Agree.symm (h : s.Agree c d) : s.Agree d c := fun _ hi => (h _ hi).symm

theorem Agree.trans (h : s.Agree c d) (g : s.Agree d e) : s.Agree c e :=
  fun _ hi => (h _ hi).trans (g _ hi)

theorem Agree.of_refines (h : s.Agree c d) (g : s.Refines t) : t.Agree c d :=
  fun _ hi => h _ (g.kept _ hi)

theorem Agree.on (h : s.Agree c d) (g : s.On c D) : s.On d D :=
  fun i hi ne => g i hi (by rwa [h i hi])

theorem On.of_refines (h : s.On c D) (g : s.Refines t) :
    ∃ D', t.On c D' := by
  by_cases pos : t.Hit c
  · obtain ⟨a,ha,na⟩ := pos
    refine ⟨t.tint a,fun i hi ne => g.same i a ?_⟩
    exact (h i (g.kept i hi) ne).trans (h a (g.kept a ha) na).symm
  · exact ⟨D,fun i hi ne => False.elim (pos ⟨i,hi,ne⟩)⟩

section Operation

variable [DecidableEq R]

def erase (s : Front R) (i : R) : Front R :=
  ⟨fun j => if j = i then false else s.keep j,s.tint⟩

def join (s : Front R) (i j : R) : Front R :=
  ⟨s.keep,merge s.tint i j⟩

theorem refines_erase (s : Front R) (i : R) : s.Refines (s.erase i) := by
  refine ⟨?_,fun _ _ h => h⟩
  intro j hj
  by_cases eq : j = i
  · simp [erase,eq] at hj
  · simpa [erase,eq] using hj

theorem refines_join (s : Front R) (i j : R) : s.Refines (s.join i j) := by
  refine ⟨fun _ h => h,?_⟩
  intro a b eq
  simp only [join,merge,eq]

theorem join_tint {i j a b : R} (h : (s.join i j).tint a = (s.join i j).tint b) :
    s.tint a = s.tint b ∨
      (s.tint a = s.tint i ∨ s.tint a = s.tint j) ∧
      (s.tint b = s.tint i ∨ s.tint b = s.tint j) := by
  simp only [join,merge] at h
  split at h <;> split at h <;> grind

variable [Fintype R]

/-- Both deletion and a genuine color merger pay for a failed comparison. -/
def mass (s : Front R) : ℕ :=
  (univ.filter fun i => s.keep i = true).card + numClasses s.tint

theorem mass_le (s : Front R) : s.mass ≤ 2 * Fintype.card R := by
  have h₁ := card_filter_le (s := (univ : Finset R)) (p := fun i => s.keep i = true)
  have h₂ := card_image_le (s := (univ : Finset R)) (f := s.tint)
  simp only [card_univ] at h₁ h₂
  unfold mass numClasses
  omega

theorem mass_erase (s : Front R) (i : R) (h : s.keep i = true) :
    (s.erase i).mass < s.mass := by
  unfold mass
  apply Nat.add_lt_add_right
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨i,by simp [h],by simp [erase]⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(s.refines_erase i).kept _ (mem_filter.mp hj).2⟩

theorem mass_join (s : Front R) (i j : R) (h : s.tint i ≠ s.tint j) :
    (s.join i j).mass < s.mass :=
  Nat.add_lt_add_left (merge_decreases s.tint i j h) _

end Operation

end Front

end GMP.Panels
