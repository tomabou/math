import GMP.Panels.Sweep

/-!
# A stack of arbitrary finite widths

The first width is the number of possible central slots. Each following
width is one rectangle lower, ending at the source count. The stack can
be constructed from the width list at runtime. The semantic statement
uses only binary minors and pairs of active sources.
-/

namespace GMP.Panels.Program

open UMP.Root UMP.Root.UnitStep

/-- Numerical input and residuals, in descending order of depth. -/
def Matrices (n : ℕ) : List ℕ → Type
  | [] => Fin n → Bool
  | r::ds => Table (Fin r) (Fin n) × Matrices r ds

def Memory (n : ℕ) : List ℕ → Type
  | [] => Unit
  | r::ds => Registry (Fin n) (Memory r ds)

/-- A witness lists the two selected indices at each succeeding depth. -/
def Witness : List ℕ → Type
  | [] => Unit
  | r::ds => Path (Fin r) (Witness ds)

abbrev Pick (n : ℕ) (ds : List ℕ) := Choice (Fin n) (Witness ds)

/-- Regularity at a fixed numerical state has no formal indeterminates. -/
def Regular (n : ℕ) : (ds : List ℕ) →
    Matrices n ds → Fin n → Fin n → Witness ds → Prop
  | [] => OriginPath
  | r::ds => fun a => Chain a.1 (Regular r ds a.2)

def device (n : ℕ) : (ds : List ℕ) →
    Device (Fin n) (Memory n ds) (Witness ds) (Matrices n ds)
  | [] => base (Fin n)
  | r::ds => (device r ds).up (Fin n) (ordered (List.finRange r))

theorem depth (n : ℕ) (ds : List ℕ) : (device n ds).depth = ds.length := by
  induction ds generalizing n with
  | nil => rfl
  | cons r ds ih => exact congrArg Nat.succ (ih r)

theorem capacity (n : ℕ) (ds : List ℕ) : (device n ds).capacity ≤ 2 * (n + ds.sum) := by
  induction ds generalizing n with
  | nil => exact Nat.zero_le _
  | cons r ds ih =>
    change (device r ds).capacity + 2 * Fintype.card (Fin n) ≤ _
    rw [Fintype.card_fin,List.sum_cons]
    have := ih r
    omega

/-- A field of proof variables exists for each width list. Field operations
on these fields play no part in the program or the condition Regular. -/
theorem model (n : ℕ) (ds : List ℕ) :
    ∃ (K X : Type) (_ : Field K) (_ : Bit →+* K)
      (v : Matrices n ds → Fin n → X → K) (ok : Matrices n ds → Memory n ds → Prop),
      Model (device n ds) v ok (Regular n ds) := by
  induction ds generalizing n with
  | nil =>
    exact ⟨Bit,Fin n,inferInstance,RingHom.id Bit,_,_,base_model (Fin n)⟩
  | cons r ds ih =>
    obtain ⟨K,X,inst,σ,v,ok,h⟩ := ih r
    let ρ := (asGeneric (Fin r) K).comp (MvPolynomial.C.comp σ)
    exact ⟨RationalWeights (Fin r) K,X,inferInstance,ρ,_,_,
      h.up (J := Fin n) σ (ordered (List.finRange r))
        (ordered_law _ (List.mem_finRange ·))⟩

/-- Independent numerical update for replay. The proof of regularity is
not an input to this function. -/
def pivot (n : ℕ) : (ds : List ℕ) → Matrices n ds → Pick n ds → Matrices n ds
  | [] => fun a p => erase a p.1.1 p.1.2
  | r::ds => fun a p =>
    if good : Cross (a.1 p.1.1) (a.1 p.1.2) p.2.1.1 p.2.1.2 then
      let step : Pivot (Fin r) Bit := ⟨p.2.1.1,p.2.1.2,a.1 p.1.1,a.1 p.1.2,good⟩
      (update step a.1, pivot r ds a.2 p.2)
    else a

theorem commit_eq (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (b : Memory n ds)
    (p : Pick n ds) :
    ((device n ds).commit a b p.1.1 p.1.2 p.2).1 = pivot n ds a p := by
  induction ds generalizing n with
  | nil => rfl
  | cons r ds ih =>
    rw [device,pivot]
    simp only [Device.up]
    split
    · rename_i yes
      erw [dite_eq_left yes]
      exact Prod.ext rfl (ih r a.2 b.2 p.2)
    · rename_i no
      erw [dite_eq_right no]

/-- Each committed pair passes all binary tests in the residuals that
actually preceded it. The final state is obtained by replaying that list. -/
inductive Run (n : ℕ) (ds : List ℕ) :
    Matrices n ds → List (Pick n ds) → Matrices n ds → Prop where
  | nil (a) : Run n ds a [] a
  | cons {a b p ps} (good : Satisfies (Regular n ds) a p)
      (later : Run n ds (pivot n ds a p) ps b) : Run n ds a (p::ps) b

theorem replay_run {n : ℕ} {ds : List ℕ} {ok : Matrices n ds → Memory n ds → Prop}
    {a b : Matrices n ds} {ps : List (Pick n ds)}
    (h : Replay (device n ds) plain ok (Regular n ds) a ps b) : Run n ds a ps b := by
  induction h with
  | nil => exact .nil _
  | @cons x p ps b _ hp _ ih =>
    refine .cons hp ?_
    rw [← commit_eq n ds x.1 x.2 p]
    exact ih

/-- The top-level batch for a raw stack. A second policy can use the
generic Model.batch theorem to add terminal realization and closure. -/
def run (n : ℕ) (ds : List ℕ) (a : Matrices n ds)
    (qs : List (Fin n × Fin n)) (cap : ℕ) :=
  sweep (device n ds) plain qs cap ((device n ds).initial a)

/-- Unconditional statement for the fully specified ordered comparator.
Attempts count local comparisons, not the cost of an ordered list search. -/
theorem run_spec (n : ℕ) (ds : List ℕ) (a : Matrices n ds)
    (qs : List (Fin n × Fin n)) (cap : ℕ) :
    let result := run n ds a qs cap
    Run n ds a result.chosen result.final.1 ∧
    result.chosen.length ≤ cap ∧
    result.attempts ≤ 4 * (n + ds.sum) + result.chosen.length * ds.length ∧
    (result.chosen.length < cap → ∀ i j, (i,j) ∈ qs →
      ¬ ∃ path, Regular n ds result.final.1 i j path) := by
  obtain ⟨K,X,inst,_,v,ok,h⟩ := model n ds
  obtain ⟨trace,limit,cost,miss⟩ := h.batch (plain_legit _ _ _ _) qs cap a
  refine ⟨replay_run trace,limit,?_,miss⟩
  rw [depth] at cost
  apply cost.trans
  exact Nat.add_le_add_right (by have := capacity n ds; omega) _

end GMP.Panels.Program
