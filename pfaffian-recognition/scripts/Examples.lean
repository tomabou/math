import PfaffianRecognition

/-!
Concrete checks with the same sign convention as the main theorem.
No part of this file is imported by the proof.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Examples
open BoundedRank.Algorithm

def k4 : Graph 4 6 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

lemma k4_simple : Simple k4 := by
  constructor
  · decide
  · intro i j; exact (by decide : ∀ i j, k4 i = k4 j → i = j) i j

/-- Reverse just 02. -/
def k4_direction : Direction 6 := fun i => decide (i = 1)

def k4_rows : Fin 3 → Fin 4 → Fin 4 :=
  ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def k4_pm (r : Fin 3) : Perm 4 :=
  Function.Involutive.toPerm (k4_rows r)
    ((by decide : ∀ i j, k4_rows i (k4_rows i j) = j) r)

lemma k4_parity : ∀ r, parity k4 (k4_pm r) k4_direction = 0 := by decide

lemma k4_all {σ : Perm 4} (p : Perfect k4 σ) : ∃ r, σ = k4_pm r := by
  have list : ∀ a b c d : Fin 4, let f := ![a,b,c,d]
      (∀ i, f (f i) = i ∧ i ≠ f i) → ∃ r, ∀ i, f i = k4_rows r i := by decide
  have e : ![σ 0,σ 1,σ 2,σ 3] = (σ : Fin 4 → Fin 4) := by
    funext i
    fin_cases i <;> rfl
  have h := list (σ 0) (σ 1) (σ 2) (σ 3)
  dsimp only at h
  rw [e] at h
  obtain ⟨r,t⟩ := h fun i => by
    obtain ⟨_,j⟩ := p.2 i
    exact ⟨p.twice i,j.ne k4_simple⟩
  exact ⟨r,Equiv.ext t⟩

theorem k4_yes : Yes k4 := by
  apply (yes_iff k4_simple).mpr
  refine ⟨k4_direction,fun σ τ p q => ?_⟩
  obtain ⟨r,rfl⟩ := k4_all p
  obtain ⟨s,rfl⟩ := k4_all q
  rw [k4_parity,k4_parity]

example {t : Plan} (h : t.Sound) :
    (runField (recognize t 4 6) k4).value = true :=
  (recognize_correct h k4).mpr k4_yes

/-- Two nonzero terms cancel in D, but only one violates the equation.
The polynomial evaluation in the deletion search still detects it. -/
def squareWeights : Fin 6 → Bit := ![1,1,0,0,1,1]

def allForward : Bits 6 := assignment (fun _ => false) false

lemma k4_sum (f : Perm 4 → Bit) :
    ∑ σ ∈ matchings k4, f σ = ∑ r, f (k4_pm r) := by
  have eq : matchings k4 = Finset.univ.image k4_pm := by
    ext σ
    rw [mem_matchings,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨r,t⟩ := k4_all h
      exact ⟨r,Finset.mem_univ _,t.symm⟩
    · rintro ⟨r,_,rfl⟩
      exact ⟨rfl,(by decide : ∀ r i, ∃ e, Joins k4 e i (k4_pm r i)) r⟩
  rw [eq,Finset.sum_image]
  intro a _ b _ eq
  exact (by decide : ∀ i j, k4_pm i 0 = k4_pm j 0 → i = j) a b (congrArg (· 0) eq)

theorem singular_test :
    (tutte k4 squareWeights).det = 0 ∧ bad k4 allForward squareWeights = 1 := by
  have w : ∀ r, weight k4 (k4_pm r) squareWeights = ![1,1,0] r := by decide
  have v : ∀ r, residual k4 (k4_pm r) allForward = ![0,1,0] r := by decide
  rw [det_tutte,k4_sum,bad_eq k4_simple,k4_sum]
  simp only [w,v,Fin.sum_univ_three]
  simp [CharTwo.add_self_eq_zero]

def k33 : Graph 6 9 :=
  ![(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]

def k33_rows : Fin 6 → Fin 6 → Fin 6 :=
  ![![3,4,5,0,1,2], ![3,5,4,0,2,1], ![4,3,5,1,0,2],
    ![4,5,3,2,0,1], ![5,3,4,1,2,0], ![5,4,3,2,1,0]]

def k33_pm (r : Fin 6) : Perm 6 :=
  Function.Involutive.toPerm (k33_rows r)
    ((by decide : ∀ i j, k33_rows i (k33_rows i j) = j) r)

lemma k33_match (r : Fin 6) : Perfect k33 (k33_pm r) := by
  refine ⟨rfl,?_⟩
  exact (by decide : ∀ r i, ∃ e, Joins k33 e i (k33_pm r i)) r

lemma obstruction :
    ∀ j, ∑ i, constraint k33 (k33_pm i) j = if j = none then 1 else 0 := by
  decide

lemma k33_simple : Simple k33 := by
  constructor
  · decide
  · intro i j; exact (by decide : ∀ i j, k33 i = k33 j → i = j) i j

/-- Six rows sum to the crossing coordinate. -/
theorem k33_no : ¬Yes k33 := by
  intro h
  obtain ⟨b,a⟩ := (yes_iff k33_simple).mp h
  obtain ⟨s,q⟩ := (orientation_iff k33 b).mp a
  have z : ∑ i, residual k33 (k33_pm i) (assignment b s) = 0 :=
    Finset.sum_eq_zero fun i _ => q _ (k33_match i)
  simp only [residual,dot] at z
  rw [Finset.sum_comm] at z
  simp only [← Finset.sum_mul,obstruction,ite_mul,one_mul,zero_mul] at z
  simp [unpack,assignment] at z

example {t : Plan} (h : t.Sound) :
    (runField (recognize t 6 9) k33).value = false :=
  Bool.eq_false_iff.mpr fun e => k33_no ((recognize_correct h _).mp e)

def edgeless (n : ℕ) : Graph n 0 := Fin.elim0

lemma edgeless_simple (n : ℕ) : Simple (edgeless n) :=
  ⟨fun e => e.elim0,fun {e} => e.elim0⟩

/-- Covers the empty graph and graphs with no perfect matching. -/
theorem edgeless_yes (n : ℕ) : Yes (edgeless n) := by
  refine (yes_iff (edgeless_simple n)).mpr ⟨Fin.elim0,?_⟩
  intro σ τ _ _
  simp [parity,cr]

example (G : Graph 3 2) (e : G 0 = G 1) (t : Plan) (h : t.Sound) :
    (runField (construct t 3 2) G).value = none := by
  have a := construct_correct h G
  cases q : (runField (construct t 3 2) G).value with
  | none => rfl
  | some b =>
    obtain ⟨s,_⟩ := a.2 b q
    exact absurd (s.unique e) (by decide)

end Pfaffian.Examples
