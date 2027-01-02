import NR53.LadComplete
import UMP.RootVisitsRun

/-! Physical names for every band of a graded table. Central endpoints
are disjoint and occur in the exact order used by the reference sweep. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}

variable [Fintype I] [LinearOrder I]

def model (L : I → ℕ) (m : Menu I n) (st tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) : Scheme (Cell L m r) where
  R := Band L m st tip a Z
  dec := fun _ => inferInstance
  fin := fun _ => inferInstance
  low := UMP.HI.Face.Stair.Layout.low
  high := high
  order := bandOrder L m st tip a Z
  addr k i := (bandOrder L m st tip a Z k).idxOf i
  list k := by
    obtain ⟨nd,c⟩ := bandOrder_spec L m st tip a Z k
    exact ⟨c,fun i h => by rw [Nat.zero_add];exact nd.idxOf_getElem i h⟩

local notation "R" => Band L m st tip a Z (a+1)
local notation "D" => model L m st tip a Z

omit [Fintype I] [LinearOrder I] in
theorem apart {qs : List (Band L m st tip a Z (a+1) × Band L m st tip a Z (a+1))}
    (nd : qs.Nodup)
    (cover : ∀ t ∈ qs, ∃ p, t = centerPair Z p) : Scheme.Apart qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have rest := fun t ht => cover t (List.mem_cons_of_mem _ ht)
    obtain ⟨p,rfl⟩ := cover q List.mem_cons_self
    refine .cons (by intro e;have eq : false = true := congrArg (fun t : R => t.2.val) e;contradiction) ?_ ?_ (ih tail rest)
    all_goals
      intro t ht
      obtain ⟨v,rfl⟩ := rest t ht
      have ne : p ≠ v := by intro e;subst v;exact out ht
      exact ⟨fun e => ne (congrArg (fun t : R => t.1) e),
        fun e => ne (congrArg (fun t : R => t.1) e)⟩

theorem central : Scheme.Apart (centralPairs L m st tip a Z) := by
  obtain ⟨nd,c⟩ := centralPairs_spec L m st tip a Z
  exact apart nd (fun _ e => (c _).mp e)

theorem center_bound :
    (centralPairs L m st tip a Z).length ≤ (D).width (a+1) := by
  have m₁ := (centralPairs_spec L m st tip a Z).1
  have m₂ := (centralPairs_spec L m st tip a Z).2
  have nd := m₁.map_on (f := Prod.fst) (by
    intro i hi j hj e
    obtain ⟨p,rfl⟩ := (m₂ _).mp hi
    obtain ⟨w,rfl⟩ := (m₂ _).mp hj
    have eq : p = w := congrArg (fun t : R => t.1) e
    rw [eq])
  have u := nd.length_le_card
  rw [List.length_map] at u
  exact u.trans ((D).count (a+1)).le

variable [Field F] [DecidableEq F]

theorem canonical (G : Matrix (Cell L m r) (Cell L m r) F) :
    (D).Proof (a+1) G (centralPairs L m st tip a Z) (bandSweep st tip a Z G) :=
  bandSweep_trace st tip a Z G

end NR53.Ladder.Bands
