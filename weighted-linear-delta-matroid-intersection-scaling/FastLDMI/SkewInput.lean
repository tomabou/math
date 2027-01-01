import FastLDMI.Skew
import LDMI.Input
import Mathlib.Data.Fin.SuccPred

/-!
# Translating twists and projection witnesses

The extra private index is the last member of each private range. It is never
twisted. No old private coordinate, twist bit or weight changes its meaning.
-/

namespace FastLDMI
open LDMI Finset
open scoped symmDiff

variable {E K W : Type} {x y : ℕ}

namespace Skew

def oldIndex (i : Fin (x+1)) : Option (Fin x) :=
  if h : i.val < x then some ⟨i.val, h⟩ else none

@[simp] theorem oldIndex_last (x : ℕ) : oldIndex (Fin.last x) = none := by
  simp [oldIndex]

@[simp] theorem oldIndex_cast (i : Fin x) : oldIndex i.castSucc = some i := by
  simp [oldIndex, i.isLt]

def index : E ⊕ Fin (x+1) → Option (E ⊕ Fin x)
  | .inl e => some (.inl e)
  | .inr k => (oldIndex k).map Sum.inr

def back : Option (E ⊕ Fin x) → E ⊕ Fin (x+1)
  | none => .inr (Fin.last _)
  | some (.inl e) => .inl e
  | some (.inr k) => .inr k.castSucc

@[simp] theorem index_back (j : Option (E ⊕ Fin x)) : index (back j) = j := by
  rcases j with _ | (e | k) <;> simp [index, back]

@[simp] theorem back_index (j : E ⊕ Fin (x+1)) : back (index j) = j := by
  rcases j with e | k
  · rfl
  rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;> simp [index, back]

theorem index_injective : Function.Injective (index (E := E) (x := x)) :=
  Function.LeftInverse.injective back_index

def projectSet (Z : Finset (Fin (x+1))) : Finset (Fin x) :=
  univ.filter fun i => i.castSucc ∈ Z

@[simp] theorem mem_projectSet {Z : Finset (Fin (x+1))} {i : Fin x} :
    i ∈ projectSet Z ↔ i.castSucc ∈ Z := by simp [projectSet]

variable [DecidableEq E] [Fintype E]

def expose (T : Finset (E ⊕ Fin x)) : Finset (E ⊕ Fin (x+1)) :=
  univ.filter fun j => (index j).elim false (fun i => decide (i ∈ T))

@[simp] theorem mem_expose (T : Finset (E ⊕ Fin x)) (j : E ⊕ Fin (x+1)) :
    j ∈ expose T ↔ (index j).elim false (fun i => decide (i ∈ T)) := by simp [expose]

omit [Fintype E] in
theorem mem_image_index {U : Finset (E ⊕ Fin (x+1))} {j : Option (E ⊕ Fin x)} :
    j ∈ U.image index ↔ back j ∈ U := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    simpa using hi
  · intro h
    simpa only [index_back] using mem_image_of_mem index h

theorem erase_image_index (X : Finset E) (Z : Finset (Fin (x+1))) (T : Finset (E ⊕ Fin x)) :
    eraseNone ((X.disjSum Z ∆ expose T).image index) = X.disjSum (projectSet Z) ∆ T := by
  ext i
  rw [mem_eraseNone, mem_image_index]
  cases i <;> simp [mem_symmDiff, back, index]

/-- Choose the new private witness from an arbitrary regular lifted principal
set with the right old coordinates. The new bit itself is not prescribed. -/
theorem realize_set {t : Finset (Option (E ⊕ Fin x))} {X : Finset E}
    {Z : Finset (Fin x)} {T : Finset (E ⊕ Fin x)} (he : t.eraseNone = X.disjSum Z ∆ T) :
    ∃ Z' : Finset (Fin (x+1)), projectSet Z' = Z ∧
      (X.disjSum Z' ∆ expose T).image index = t := by
  let Z₀ := Z.image Fin.castSucc
  let Z' := if none ∈ t then insert (Fin.last x) Z₀ else Z₀
  have hp : projectSet Z' = Z := by
    ext i
    simp [Z', Z₀, apply_ite (fun u => i.castSucc ∈ u)]
  refine ⟨Z', hp, ?_⟩
  ext j
  cases j with
  | none =>
    rw [mem_image_index]
    by_cases hn : none ∈ t <;>
      simp [mem_symmDiff, back, index, Z', Z₀, hn]
  | some j =>
    rw [← mem_eraseNone, ← mem_eraseNone, erase_image_index, hp, he]

section Field
variable [Field K] [DecidableEq K]

def extend (A : Mat (E ⊕ Fin x) K) : Mat (E ⊕ Fin (x+1)) K :=
  fun i j => lift A (index i) (index j)

omit [DecidableEq E] [Fintype E] in
theorem extend_alt {A : Mat (E ⊕ Fin x) K} (h : Skew A) :
    Alt (extend A) := ⟨fun _ => h.alt_lift.diag _, fun _ _ => h.alt_lift.skew _ _⟩

theorem extend_reg {A : Mat (E ⊕ Fin x) K} (h : Skew A)
    (X : Finset E) (Z : Finset (Fin x)) (T : Finset (E ⊕ Fin x)) :
    Reg A (X.disjSum Z ∆ T) ↔
      ∃ Z' : Finset (Fin (x+1)), projectSet Z' = Z ∧
        Reg (extend A) (X.disjSum Z' ∆ expose T) := by
  have eq (U : Finset (E ⊕ Fin (x+1))) :
      Reg (lift A) (U.image index) ↔ Reg (extend A) U :=
    reg_image index_injective fun _ _ _ _ => rfl
  rw [h.regular_iff]
  constructor
  · rintro ⟨t, e, r⟩
    obtain ⟨Z', p, q⟩ := realize_set e
    exact ⟨Z', p, (eq _).mp (q.symm ▸ r)⟩
  · rintro ⟨Z', rfl, r⟩
    exact ⟨_, erase_image_index _ _ _, (eq _).mpr r⟩

def augment (I : Input E (Fin x) (Fin y) K W) : Input E (Fin (x+1)) (Fin (y+1)) K W :=
  ⟨extend I.left, expose I.tl, extend I.right, expose I.tr, I.w⟩

def project (u : Triple E (Fin (x+1)) (Fin (y+1))) : Triple E (Fin x) (Fin y) :=
  (u.1, projectSet u.2.1, projectSet u.2.2)

def clean (p : Option (Triple E (Fin (x+1)) (Fin (y+1)))) : Option (Triple E (Fin x) (Fin y)) :=
  p.map project

variable {I : Input E (Fin x) (Fin y) K W}
variable (h : Skew I.left ∧ Skew I.right)
include h

theorem good : (augment I).Good := ⟨extend_alt h.1, extend_alt h.2⟩

theorem feasible {u : Triple E (Fin x) (Fin y)} :
    I.Feasible u ↔ ∃ v, project v = u ∧ (augment I).Feasible v := by
  simp only [Input.Feasible, ← reg_det]
  constructor
  · rintro ⟨l, r⟩
    obtain ⟨X, hx, lx⟩ := (extend_reg h.1 _ _ _).mp l
    obtain ⟨Y, hy, ry⟩ := (extend_reg h.2 _ _ _).mp r
    refine ⟨(u.1, X, Y), ?_, lx, ry⟩
    simp [project, hx, hy]
  · rintro ⟨v, rfl, l, r⟩
    exact ⟨(extend_reg h.1 _ _ _).mpr ⟨_, rfl, l⟩,
      (extend_reg h.2 _ _ _).mpr ⟨_, rfl, r⟩⟩

theorem recover [Field W] [LinearOrder W] [IsStrictOrderedRing W]
    {p : Option (Triple E (Fin (x+1)) (Fin (y+1)))}
    (hs : (augment I).Spec p) : I.Spec (clean p) := by
  cases p with
  | none =>
    rintro ⟨v, hv⟩
    obtain ⟨u, _, hu⟩ := (feasible h).mp hv
    exact hs ⟨u, hu⟩
  | some u =>
    refine ⟨(feasible h).mpr ⟨u, rfl, hs.1⟩, ?_⟩
    intro v hv
    obtain ⟨w, rfl, hw⟩ := (feasible h).mp hv
    exact hs.2 w hw

end Field
end Skew
end FastLDMI
