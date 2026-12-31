import Rank2.Internal.Interaction

/-! Rectangular tests indexed by two tree edges suffice in the
zero-defect case. Thus no shortest path search or general traversal
is needed by the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Rect
open Forest (Tree)

variable {m : ℕ} {T : Tree (Support.all m)}
    {i j k l : Fin m} {E R : Fin m → Fin m → Prop} {n : ℕ}

def Steps (E : Fin m → Fin m → Prop) : ℕ → Fin m → Fin m → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, E i k ∧ Steps E n k j

theorem Steps.append (h : Steps E n i j) (he : E j k) : Steps E (n+1) i k := by
  induction n generalizing i with
  | zero => rw [Steps] at h; subst i; exact ⟨k,he,rfl⟩
  | succ n ih =>
    obtain ⟨l,hl,h⟩ := h
    exact ⟨l,hl,ih h⟩

theorem Steps.last (h : Steps E (n+1) i j) : ∃ l, Steps E n i l ∧ E l j := by
  induction n generalizing i with
  | zero =>
    obtain ⟨l,he,h⟩ := h
    rw [Steps] at h
    subst l
    exact ⟨_,rfl,he⟩
  | succ n ih =>
    obtain ⟨l,he,h⟩ := h
    obtain ⟨k,hk,hj⟩ := ih h
    exact ⟨k,⟨l,he,hk⟩,hj⟩

theorem Steps.rectangles (h : Steps E n i j)
    (hd : ∀ i, R i i) (he : ∀ i j, E i j → R i j)
    (hc : ∀ i k l j, E i k → E l j → R i l → R k j → R k l → R i j) : R i j := by
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    cases n with
    | zero => rw [Steps] at h; subst i; exact hd j
    | succ n =>
      obtain ⟨k,hik,hk⟩ := h
      cases n with
      | zero => rw [Steps] at hk; subst k; exact he i j hik
      | succ n =>
        obtain ⟨l,hkl,hlj⟩ := hk.last
        exact hc i k l j hik hlj
          (ih (n+1) (by omega) ⟨k,hik,hkl⟩) (ih (n+1) (by omega) hk) (ih n (by omega) hkl)

def Edge (T : Tree (Support.all m)) (i j : Fin m) : Prop :=
  (T.parent i = j ∧ i ≠ T.root) ∨ (T.parent j = i ∧ j ≠ T.root)

theorem Edge.symm (h : Edge T i j) : Edge T j i := Or.symm h

theorem connected (T : Tree (Support.all m)) (i j : Fin m) :
    ∃ n, Steps (Edge T) n i j := by
  have root := T.descend (P := fun i => ∃ n, Steps (Edge T) n i T.root)
    ⟨0,rfl⟩ (fun i _ hi ⟨n,h⟩ => ⟨n+1,T.parent i,Or.inl ⟨rfl,hi⟩,h⟩) i rfl
  exact T.descend (P := fun j => ∃ n, Steps (Edge T) n i j)
    root (fun _ _ hj ⟨n,h⟩ => ⟨n+1,h.append (Or.inr ⟨rfl,hj⟩)⟩) j rfl

def quartet (i k l j : Fin m) : Support m := fun x => decide (x=i ∨ x=k ∨ x=l ∨ x=j)

@[simp] theorem mem_quartet (x i k l j : Fin m) :
    quartet i k l j x = true ↔ x=i ∨ x=k ∨ x=l ∨ x=j := by simp [quartet]

def slots (i k l j : Fin m) : Fin 4 → Fin m := ![i,k,l,j]

theorem slots_cover (i k l j : Fin m) : Bundle.Covers (slots i k l j) (quartet i k l j) := by
  intro x
  rw [mem_quartet]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨p,rfl⟩
    fin_cases p
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

variable {K : Type} [Field K] {a : Left m K} {C : Mid m K} {b : Right m K}
    {W : Cells m K}

theorem Edge.hit (h : Edge T i j) (hs : Bridge.Safe T C b) :
    Internal.hit (T.predicted C b) C b i j ≠ 0 := by
  rw [Forest.hit_scale (T.predicted_row C b (i := i) rfl)]
  refine mul_ne_zero (T.weight_ne hs.edges i rfl) ?_
  rcases h with ⟨rfl,hi⟩ | ⟨rfl,hj⟩
  · exact (hs.edges i rfl hi).2
  · exact (hs.edges j rfl hj).1

def Clean (T : Tree (Support.all m)) (a : Left m K) (C : Mid m K) (b : Right m K) : Prop :=
  ∀ i j, Vanishes a C b (quartet i (T.parent i) (T.parent j) j) 0

theorem Clean.local (hc : Clean T a C b) : Local a C b (Support.all m) := by
  constructor
  · intro i _
    exact (hc i i).single (by simp)
  · intro i j h _ _
    exact (hc i j).local_conditions.pair i j h (by simp) (by simp)

theorem Clean.edges (hc : Clean T a C b) (hi : Edge T i k) (hj : Edge T l j) :
    Vanishes a C b (quartet i k l j) 0 := by
  rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases hj with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · apply (hc i l).mono
    intro x; cases hx : quartet _ _ _ _ x
    · simp
    · apply le_of_eq; symm
      simp only [mem_quartet] at *
      tauto
  · exact hc i j
  · apply (hc k l).mono
    intro x; cases hx : quartet _ _ _ _ x
    · simp
    · apply le_of_eq; symm
      simp only [mem_quartet] at *
      tauto
  · apply (hc k j).mono
    intro x; cases hx : quartet _ _ _ _ x
    · simp
    · apply le_of_eq; symm
      simp only [mem_quartet] at *
      tauto

def Level (W : Cells m K) : Prop := ∀ i j, defect W i j = 0

theorem Level.isolate (hd : Level W)
    (hik : skewDefect W i k = 0) (hlj : skewDefect W l j = 0)
    (hil : skewDefect W i l = 0) (hkj : skewDefect W k j = 0)
    (hkl : skewDefect W k l = 0) : Isolated W (quartet i k l j) i j := by
  have he : ∀ x, skewDefect W x x = 0 := by simp [skewDefect]
  have hki : skewDefect W k i = 0 := (skewDefect_comm _ _ _).trans hik
  have hjl : skewDefect W j l = 0 := (skewDefect_comm _ _ _).trans hlj
  have hli : skewDefect W l i = 0 := (skewDefect_comm _ _ _).trans hil
  have hjk : skewDefect W j k = 0 := (skewDefect_comm _ _ _).trans hkj
  have hlk : skewDefect W l k = 0 := (skewDefect_comm _ _ _).trans hkl
  intro p q hp hq h₁ h₂
  refine ⟨hd p q,?_⟩
  simp only [mem_quartet] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;>
    first | assumption | exact he _ | exact (h₁ ⟨rfl,rfl⟩).elim | exact (h₂ ⟨rfl,rfl⟩).elim

end Rank2.Internal.Rect

