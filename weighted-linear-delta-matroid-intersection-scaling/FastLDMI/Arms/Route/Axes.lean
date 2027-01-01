import FastLDMI.Arms.Coordinates.Regular
import FastLDMI.Arms.Route.Search
import FastLDMI.Arms.Query

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

abbrev Pair (I : Type) := I ⊕ I

def hub : Pair I → Pair I
  | .inl i | .inr i => .inl i

def pairs (a : Finset I) := a.disjSum a

def decode (s : Finset (Pair I)) := univ.filter (fun i => inl i ∈ s)

def dropTerms (T : Type) : Pair I → Axes T I := Sum.inr

def interior (B : Mat (Axes T I) K) := mat B (dropTerms T)

def source (B : Mat (Axes T I) K) (l : T) : Pair I → K := B (inl l) ∘ dropTerms T

def Neutral (B : Mat (Axes T I) K) := ∀ a, Reg B (axes ∅ a) → a = ∅

theorem embedding (T I : Type) [Fintype I] [DecidableEq I] [DecidableEq T] :
    Frame id id (univ.image (dropTerms (I := I) T)) (dropTerms T) :=
  ⟨Sum.inr_injective,rfl,fun _ => rfl⟩

section
omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]

theorem binary : Binary (@hub I) := by
  refine ⟨fun i => by cases i <;> rfl,?_⟩
  rintro (i|i) <;> refine ⟨inr i,by simp [hub],?_⟩ <;>
    rintro (j|j) <;> simp [hub]

theorem whole_pair (a : Finset I) : Whole hub (pairs a) := by
  rintro (i|i) m (j|j) k <;> simp [pairs,hub] at m k ⊢ <;> exact k.symm ▸ m

theorem sub_pair : pairs a ⊆ pairs b ↔ a ⊆ b := by
  refine ⟨fun h i m => ?_,fun h => disjSum_mono h h⟩
  simpa [pairs] using h (show inl i ∈ pairs a by simp [pairs,m])

end

omit [Fintype T] [DecidableEq T] in
theorem packed_pair (w : Whole hub s) : pairs (decode s) = s := by
  ext i
  cases i with
  | inl i => simp [pairs,decode]
  | inr i =>
    simp [pairs,decode]
    exact ⟨fun m => w (inl i) m (inr i) rfl,fun m => w (inr i) m (inl i) rfl⟩

omit [Fintype T] [Fintype I] in
theorem named (T : Type) [DecidableEq T] (a : Finset I) :
    (pairs a).image (dropTerms T) = axes ∅ a := by
  ext i
  rcases i with i|(i|i) <;> simp [dropTerms,pairs]

omit [Fintype T] [Fintype I] in
theorem tagged (l r : T) (a : Finset I) :
    ({inl l,inl r} : Finset (Axes T I)) ∪ axes ∅ a = axes {l,r} a := by
  ext i
  rcases i with i|(i|i) <;> simp

theorem clean_inside (m : Neutral B) (e : Alt B) : Clean hub (interior B) univ := by
  refine ⟨binary,⟨fun _ => e.diag _,fun _ _ => e.skew _ _⟩,Whole.univ _,fun s _ w k => ?_⟩
  have z := (embedding T I).reg.mp k
  rw [← packed_pair w,named] at z
  rw [← packed_pair w,m _ z]
  ext i; cases i <;> simp [pairs]

theorem acceptance (m : Neutral B) (e : Alt B) (v : l ≠ r) (w : a.Nonempty) :
    Reg B (axes {l,r} a) ↔
      KernelTest (interior B) (pairs a) (source B l) (source B r) := by
  have k : Broken B (axes ∅ a) := by
    refine ⟨e,by simp;omega,fun h => w.ne_empty (m _ h)⟩
  rw [← tagged,regular_test k (by simpa using v.symm) (by simp) (by simp),interior,
    source,source,(embedding T I).kernel,named]

end FastLDMI.Arms.Route
