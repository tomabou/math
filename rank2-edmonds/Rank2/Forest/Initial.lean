import Rank2.Forest.Screen
import Rank2.Forest.PointJet

/-! Initialization by singleton components. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal
open scoped Classical

variable {K J : Type} [Field K] {m : ℕ}
    {C : Mid m K} {R : Matrix (Line m) J K} {b : Right m K} {i : Fin m}
    {D : Support m}

def singleton (i : Fin m) : Tree (onePoint i) where
  root := i
  parent := id
  depth := fun _ => 0
  mem := by simp [onePoint]
  rooted := rfl
  base := rfl
  stays := fun _ h => h
  up := by intro j hj hn; simp [onePoint,hn] at hj

theorem singleton_oriented (i : Fin m) (C : Mid m K) (b : Right m K) :
    (singleton i).Oriented C b := by
  intro j hj hn
  exact (hn (of_decide_eq_true hj)).elim

abbrev Members (D : Support m) := {i // D i = true}

theorem singles (D : Support m) :
    Partition D (fun i : Members D => onePoint i.val) := by
  constructor
  · intro i hi
    exact ⟨⟨i,hi⟩,by simp [onePoint]⟩
  · intro i j hj
    have he : j = i.val := of_decide_eq_true hj
    exact he.symm ▸ i.property
  · intro i j hne r hr
    have hi : r = i.val := of_decide_eq_true hr
    have hj : r ≠ j.val := fun e => hne (Subtype.ext (hi.symm.trans e))
    simp [onePoint,hj]

def activity (b : Right m K) : Support m := by
  classical
  exact fun i => decide (col b i ≠ 0)

theorem activity_true (b : Right m K) : Live (activity b) b :=
  fun _ h => of_decide_eq_true h

def selectedFirst (D : Support m) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) (i : Members D) : Bool := by
  classical
  exact decide (Screen (onePoint i.val) C b R)

def initial (D : Support m) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) :=
  assemble D (fun i : Members D => onePoint i.val) (fun i => singleton i.val) b
    (selectedFirst D C b R)

theorem initial_screen (t : (initial D C b R).Chosen) :
    Screen ((initial D C b R).set t) C b R :=
  of_decide_eq_true t.property

variable [Fintype J] {v : Matrix J Unit K}

theorem Distinct.inactive_zero (h : Distinct R v) (i : Fin m)
    (hi : activity (R*v) i = false) : ∀ j c, R (i,j) c = 0 := by
  intro j c
  by_contra he
  have hn := h i ⟨j,c,he⟩
  simp [activity,hn] at hi

theorem initial_valid (C : Mid m K) (h : Distinct R v) :
    (initial (activity (R*v)) C (R*v) R).Valid C (R*v) R := by
  apply assemble_valid (singles _) (activity_true _) h.inactive_zero
  · exact fun i => singleton_oriented _ _ _
  · exact fun _ hi => of_decide_eq_true hi
  · intro i hi
    refine screening_failure _ (fun j hj => activity_true _ j ((singles _).inside i _ hj)) ?_
    exact of_decide_eq_false hi

end Rank2.Forest
