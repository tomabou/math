import FastLDMI.Expose.Variation
import FastLDMI.Core.Physical

/-!
# Testing arbitrary optional pairs using a generic coefficient

Adding a single independent alternating entry corresponds to the choice
of keeping or deleting a pair. The resulting statement over a rational
function field is used for a proof, not an algorithm for deciding it.
-/
open LDMI Finset Sum
namespace FastLDMI.Star

variable {T I F : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field F]
  {A : Mat (Axes T I) F} {s d : Finset I} {t : Finset T} {z : I → F} {i : I}

def extra (s : Finset I) (z : I → F) : Mat (Axes T I) F
  | inr (inl i), inr (inr j) => if i = j ∧ i ∈ s then z i else 0
  | inr (inr j), inr (inl i) => if i = j ∧ i ∈ s then -z i else 0
  | _,_ => 0

def shifted (A : Mat (Axes T I) F) (s : Finset I) (z : I → F) : Mat (Axes T I) F :=
  fun x y => A x y + extra s z x y

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem shift_alt (a : Alt A) (s : Finset I) (z : I → F) : Alt (shifted A s z) := by
  constructor
  · rintro (_|(_|_)) <;> simp [shifted,extra,a.diag]
  · intro x y
    rw [shifted,shifted,a.skew,neg_add]
    congr 1
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> simp [extra]
    all_goals split <;> simp

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem shift_empty (A : Mat (Axes T I) F) (z : I → F) : shifted A ∅ z = A := by
  funext x y
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> simp [shifted,extra]

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem shift_const (D : Differential F) (C : ∀ x y, D.d (A x y) = 0)
    (flat : ∀ i ∈ s, D.d (z i) = 0) (x y : Axes T I) : D.d (shifted A s z x y) = 0 := by
  rw [shifted,map_add,C,zero_add]
  rcases x with i|(i|i) <;> rcases y with j|(j|j) <;>
    simp only [extra] <;> first | exact map_zero _ | skip
  all_goals split <;> (try simp only [map_neg,map_zero,neg_eq_zero]) <;> grind

theorem single_pair (D : Differential F) (a : Alt A) (C : ∀ x y, D.d (A x y) = 0)
    (flat : ∀ j ∈ s, D.d (z j) = 0) (fresh : D.d (z i) ≠ 0)
    (mem : i ∈ d) (out : i ∉ s) :
    Reg (shifted A (insert i s) z) (axes t d) ↔
      Reg (shifted A s z) (axes t d) ∨ Reg (shifted A s z) (axes t (d.erase i)) := by
  let x : Axes T I := inr (inl i)
  let y : Axes T I := inr (inr i)
  have e : axes t (d.erase i) = ((axes t d).erase x).erase y := by
    ext b; rcases b with _|(_|_) <;> simp [x,y,mem_erase]
  rw [e]
  refine Pf.independent D (shift_alt a _ _) (shift_alt a _ _) (shift_const D C flat)
    fresh (by simp [x,mem]) (by simp [x,y,mem]) ?_ ?_ ?_
  · rintro (u|(u|u)) hu (v|(v|v)) hv <;>
      simp only [shifted,extra,mem_insert,x] at * <;> grind
  · rintro (u|(u|u)) hu <;> simp only [shifted,extra,mem_insert,x,y] at * <;> grind
  · simp [x,y,shifted,extra,out]


structure Independent (A : Mat (Axes T I) F) (z : I → F) (D : I → Differential F) : Prop where
  coeff : ∀ i x y, (D i).d (A x y) = 0
  fresh : ∀ i, (D i).d (z i) ≠ 0
  flat : ∀ i j, j ≠ i → (D i).d (z j) = 0

theorem optional (D : I → Differential F) (a : Alt A) (free : Independent A z D)
    (sub : s ⊆ d) (t : Finset T) :
    Reg (shifted A s z) (axes t d) ↔
      ∃ f ⊆ d, d \ s ⊆ f ∧ Reg A (axes t f) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [shift_empty,sdiff_empty]
    refine ⟨fun h => ⟨d,Subset.rfl,Subset.rfl,h⟩,?_⟩
    rintro ⟨f,hf,le,g⟩
    rwa [Subset.antisymm le hf]
  | @insert i s out ih =>
    have mem : i ∈ d := sub (mem_insert_self _ _)
    have sd : s ⊆ d := by grind
    have ss : s ⊆ d.erase i := by grind
    have flat (j : I) (hj : j ∈ s) := free.flat i j (by grind)
    rw [single_pair (D i) a (free.coeff i) flat (free.fresh i) mem out,ih sd,ih ss]
    constructor
    · rintro (⟨f,hf,lo,ok⟩ | ⟨f,hf,lo,ok⟩) <;> exact ⟨f,by grind,by grind,ok⟩
    · rintro ⟨f,hf,lo,ok⟩
      by_cases e : i ∈ f
      · exact Or.inl ⟨f,hf,by grind,ok⟩
      · exact Or.inr ⟨f,by grind,by grind,ok⟩

theorem all_optional (D : I → Differential F) (a : Alt A) (free : Independent A z D)
    (t : Finset T) :
    Reg (shifted A univ z) (axes t univ) ↔ ∃ f, Reg A (axes t f) := by
  simpa using optional D a free (s := univ) (d := univ) Subset.rfl t

end FastLDMI.Star
