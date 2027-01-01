import FastLDMI.HI.Clock

/-!
# Advancing the dual after a complete scan

The cuts of a single round are disjoint and have unit length.  A cut
adds one to the charge of a vertex inside it. Across an edge that
contribution exactly pays the new separation unless both ends lie in the
same cut, in which case two units can be spent by the two labels.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {U : Type} [DecidableEq U]

def charge (D : CutList U) (x : U) : ℤ :=
  (D.map fun e => if x ∈ e.1 then (e.2 : ℤ) else 0).sum

def together (D : CutList U) (x y : U) : ℤ :=
  (D.map fun e => if x ∈ e.1 ∧ y ∈ e.1 then (e.2 : ℤ) else 0).sum

theorem Clear.charge_zero {D : CutList U} {x : U} (h : Clear D x) : charge D x = 0 := by
  induction D with
  | nil => rfl
  | cons e l ih =>
    rw [show charge (e::l) x = (if x ∈ e.1 then (e.2 : ℤ) else 0) + charge l x by
      simp [charge],if_neg (h e (by simp)),ih h.tail,zero_add]

theorem together_nn (D : CutList U) (x y : U) : 0 ≤ together D x y := by
  induction D with
  | nil => exact le_rfl
  | cons e l ih =>
    simp only [together,List.map_cons,List.sum_cons] at *
    split <;> omega

theorem charge_eq (D : CutList U) (x y : U) :
    CutList.dist D x y + 2 * together D x y = charge D x + charge D y := by
  induction D with
  | nil => rfl
  | cons e l ih =>
    simp only [CutList.dist,together,charge,List.map_cons,List.sum_cons] at *
    by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;>
      simp [hx,hy] <;> omega

theorem dist_append (D L : CutList U) (x y : U) :
    CutList.dist (D ++ L) x y = CutList.dist D x y + CutList.dist L x y := by
  simp [CutList.dist]

def move (p δ : U → ℤ) (D : CutList U) (x : U) : ℤ :=
  p x + δ x + charge D x

theorem move_eq (p δ : U → ℤ) (D : CutList U) (x y : U) :
    move p δ D x + move p δ D y =
      p x + p y + δ x + δ y + 2 * together D x y + CutList.dist D x y := by
  unfold move
  have := charge_eq D x y
  omega

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] {B : Mat (V T I R) K} {a : Finset R} {L D : CutList (V T I R)}
    {p δ : V T I R → ℤ} {d : ℕ}

theorem ProperCut.no_root {C : Finset (V T I R)} (h : ProperCut a C) (u : T) :
    root u ∉ C := by
  obtain ⟨j,e,c,_,_,_,rfl⟩ := h
  simp [root,tip,slots]

theorem ProperCut.real {C : Finset (V T I R)} (h : ProperCut a C) (i : I) :
    fst i ∈ C ↔ snd i ∈ C := by
  obtain ⟨j,e,c,_,_,_,rfl⟩ := h
  simp [fst,snd,tip,slots]

theorem no_split (h : ∀ e ∈ D, ProperCut a e.1) (i : I) :
    CutList.dist D (fst i) (snd i) = 0 := by
  induction D with
  | nil => rfl
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    simp only [CutList.dist,List.map_cons,List.sum_cons] at *
    rw [if_pos (h.1.real i),this,zero_add]

/-- The increment proof needs only the previous certificate and the
contacts that could lose slack. -/
structure Tick (B : Mat (V T I R) K) (a : Finset R) (L : CutList (V T I R))
    (p δ : V T I R → ℤ) (D : CutList (V T I R)) : Prop where
  proper : ∀ u ∈ D, ProperCut a u.1
  terminal : ∀ i, δ (root i) = -1
  real : ∀ i, δ (fst i) + δ (snd i) + 2 * together D (fst i) (snd i) = 0
  aux : ∀ j ∈ a, δ (bud j) + δ (tip j) + 2 * together D (bud j) (tip j) = 0
  slack : ∀ x y, Edge B x y → δ x + δ y + 2 * together D x y < 0 →
    CutList.dist L x y ≤ p x + p y + δ x + δ y

theorem Safe.tick (s : Safe B a L p d) (r : Tick B a L p δ D) :
    Safe B a (D ++ L) (move p δ D) (d+1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u h
    exact (List.mem_append.mp h).elim (r.proper u) (s.proper u)
  · intro i
    have free : Clear D (root i) := fun e he => (r.proper e he).no_root i
    rw [move,s.terminal,r.terminal,free.charge_zero]
    omega
  · intro i
    rw [move_eq,s.real,no_split r.proper]
    have := r.real i
    omega
  · intro j hj
    rw [move_eq,s.auxiliary j hj,dist_append]
    have := r.aux j hj
    omega
  · intro x y e
    rw [move_eq,dist_append]
    by_cases k : δ x + δ y + 2 * together D x y < 0
    · have := r.slack x y e k
      have := together_nn D x y
      omega
    have := s.lower x y e
    omega

end FastLDMI.HI
