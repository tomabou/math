import PfaffianRecognition.Elimination

/-!
# Recognition and construction

The first coordinate of the homogeneous system is the crossing switch.
If it can be one, some column of the computed projection already has a
one there. Reading its remaining edge bits constructs the orientation.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank

variable {n m g : ℕ} {F : Type} [Field F] {G : Graph n m}
  {C : Family m} {t : Plan} {b : Direction m}

def select (C : Family m) : Option (Direction m) :=
  (pick (fun i => C i none)).elim none (fun i => some (orient (C i)))

def system (t : Plan) (G : Graph n m) (grid : Fin g → F) : Family m :=
  reduce t.last grid G (center t G grid)

def solve (t : Plan) (G : Graph n m) (grid : Fin g → F) : Option (Direction m) :=
  select (system t G grid)

/-- Concrete success and failure specifications, including vacuity. -/
def Correct (G : Graph n m) (out : Option (Direction m)) : Prop :=
  (out = none ↔ ¬ Recognizable G) ∧ ∀ b, out = some b → IsPfaffian G b

theorem select_some (a : Projection G C) (h : select C = some b) : IsPfaffian G b := by
  unfold select at h
  cases p : pick (fun i => C i none) with
  | none => rw [p] at h; contradiction
  | some i =>
    rw [p,Option.elim_some] at h
    cases h
    exact orientation_of_solves (pick_some (p := fun j => C j none) p) (a.solves i)

theorem select_ok (a : Projection G C) : Correct G (select C) := by
  refine ⟨⟨?_,?_⟩,fun _ => select_some a⟩
  · rintro h ⟨b,s⟩
    obtain ⟨r,v⟩ := (orientation_iff G b).mp s
    have f := a.fixes _ v none
    have z : pick (fun i => C i none) = none := by
      unfold select at h
      cases p : pick (fun i => C i none) <;> simp [p] at *
    have q (i : Ix m) : unpack (C i) none = 0 :=
      if_neg (pick_none.mp z i)
    simp only [combine,q,mul_zero,Finset.sum_const_zero] at f
    exact zero_ne_one (α := Bit) f
  · intro h
    cases p : select C with
    | none => rfl
    | some b => exact (h ⟨b,select_some a p⟩).elim

lemma Correct.isSome {out : Option (Direction m)} (a : Correct G out) :
    out.isSome = true ↔ Recognizable G := by
  rw [Option.isSome_iff_ne_none,ne_eq,a.1,not_not]

variable [CharP F 2] [Infinite F]

theorem system_projection (cfg : t.Sound) (h : Simple G)
    {grid : Fin (width t m) → F} (inj : Function.Injective grid) :
    Projection G (system t G grid) :=
  reduce_ok h (center_complete cfg h (WS.grid_card inj).ge)

theorem solve_correct (cfg : t.Sound) (h : Simple G)
    {grid : Fin (width t m) → F} (inj : Function.Injective grid) :
    Correct G (solve t G grid) := select_ok (system_projection cfg h inj)

end Pfaffian
