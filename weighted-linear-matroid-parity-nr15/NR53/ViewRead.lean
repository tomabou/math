import NR53.ViewEvents

/-! Agreement of the supplied records with the original scan inputs, including both price-filtered matrices and all parent and rank data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}

structure Formed (n : ℕ) (a : Film F) : Prop where
  dim : a.1.1 = n
  width : a.2.1.1 = logFactor n

theorem exhibit_initial (f : Formed n a) (h : Exhibit a 0 x) :
    initialUse ((firstArgs a).1.1,openGrid a.1.2 (firstArgs a).1.1) =
      (litData x.1.1,logFactor n) := by
  obtain ⟨z,t,u⟩ := h
  simp only [initialUse,firstArgs,openGrid,u,dock,t.exact,f.width]
  rfl

def popped (a : Film F) (i : ℕ) (s : Pocket F) : WorkArg F :=
  let b := (stepArgs ((a,i),s)).1.1
  (b,grids a.1.2 b)

theorem TopsAt.pile (t : TopsAt a i x) (f : Formed n a) :
    shortPile (a.2.2.1 i).2 n = shortPile (topValues x) n := by
  funext j
  by_cases h : j < n
  · simp only [shortPile,tab_in _ _ h,t j (h.trans_eq f.dim.symm)]
  · simp [shortPile,tab,h]

theorem grid_zero (r : ℕ) (u : BatchArg F) :
    grids r u 0 = shine r u.1.1.1.1 := rfl

theorem grid_one (r : ℕ) (u : BatchArg F) :
    grids r u 1 = shine r u.1.1.2.1.1 := rfl

theorem popped_eq (f : Formed n a) (h : x.1.1.1.1.1.1 = n)
    (p : Plays a i x (d::ds)) (s : Pocket F) :
    popSize (popped a i s) = n ∧
    ∀ v : Held.Frame F, expandStep (popped a i s) =
      shortInput x n a.2.1.2 d (reloaded x n v s) := by
  cases p with
  | step o t l next =>
    obtain ⟨v,e,q⟩ := o
    obtain ⟨u,y,g⟩ := next.showing
    have b : popSize (popped a i s) = n := by
      simp only [popSize,popped,stepArgs,q,dock,Scope.plate,h]
    refine ⟨b,?_⟩
    intro b'
    rw [expandStep,b]
    simp only [wireUp,popped,stepArgs,grid_zero,grid_one,q,g,l,
      t.pile f,dock,e.exact,y.exact,f.width]
    rfl

end NR53.Front.Look
