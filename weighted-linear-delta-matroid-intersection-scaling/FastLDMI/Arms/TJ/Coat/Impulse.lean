import FastLDMI.Arms.TJ.Coat.Stage

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

def unit (K : Type) [Field K] (i : V) : List V → Measured (V → K)
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | j::l =>
    let a := unit K i l
    ⟨Function.update a.result j (if j = i then 1 else 0),
      a.time+steps [.read,.jump,.read,.read,.jump,.read,.write,.jump]⟩

theorem unit_read (K : Type) [Field K] (i : V) (l : List V) :
    (unit K i l).time = 8*l.length+3 ∧
    ∀ j, (unit K i l).result j = if j ∈ l ∧ j = i then 1 else 0 := by
  induction l with
  | nil => simp [unit,steps]
  | cons j l ih =>
    refine ⟨?_,?_⟩
    · change (unit K i l).time+8 = _
      rw [ih.1,List.length_cons];omega
    intro k
    by_cases e : k = j
    · subst k;simp [unit]
    simp [unit,e,ih.2]

theorem unit_eq (d : Axis V) (K : Type) [Field K] (a : i ∈ s) :
    (unit K i (Coordinates.order d s)).result = Star.unitVec K i := by
  ext j
  rw [(unit_read _ _ _).2]
  by_cases e : j = i <;> simp [e,a]

variable [DecidableEq K]

def impulse (d : Axis V) (s : Finset V) (E : TF.Engine V K) (i : V) : Measured ℕ :=
  let r := unit K i (Coordinates.order d s)
  let t := E.eval r.result
  let z := Route.first t.result
  ⟨z.result,r.time+t.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.jump,.write]⟩

theorem impulse_spec (d : Axis V) (a : Stage h B A D m F E u c) (e : exposed D m A i) :
    ∃ p, (impulse d A.zone E i).result = p.val ∧ F.starts (Star.unitVec K i) p := by
  obtain ⟨q,b⟩ := exposed_start a.rule e
  dsimp only [impulse]
  rw [unit_eq d _ e.1,a.good.run]
  have z := drop_eq (unit_blank (K:=K) (exposed_away e))
  simp only [project_dot,z]
  exact Route.first_spec (fun g => b.2 (g q))

theorem impulse_time (d : Axis V) (a : Stage h B A D m F E u c) (i : V) :
    (impulse d A.zone E i).time ≤ (c+30)*A.zone.card := by
  let x := unit K i (Coordinates.order d A.zone)
  have z := a.good.time x.result
  have g := Route.first_time (E.eval x.result).result
  rw [show (E.eval x.result).result.length = n by rw [a.good.run,List.length_ofFn]] at g
  change x.time+(E.eval x.result).time+(Route.first (E.eval x.result).result).time+8 ≤ _
  have j : x.time = 8*A.zone.card+3 := by
    rw [show x = unit K i (Coordinates.order d A.zone) from rfl,
      (unit_read _ _ _).1,Coordinates.length_order]
  rw [j,←a.rule.dim,Nat.add_mul]
  omega

end Coat

end
end FastLDMI.Arms.TJ
