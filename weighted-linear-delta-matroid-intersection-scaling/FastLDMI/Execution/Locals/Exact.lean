import FastLDMI.Execution.Locals.Exec

/-! # Whole-program equality for every input, output and tape -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K]

theorem Plan.exact (p : Bank m i K) (f : Plan m i K Γ A) (x : Γ) (y : A) (l : Tape m i K) :
    f.Exec p x y l ↔ y = (f.eval p x).value ∧ l = (f.eval p x).tape := by
  induction f generalizing l with
  | read | «seal» | invoke => rfl
  | bind f g u v =>
    simp only [Exec,eval,Script.seq,u,v]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  | choose b f g u v =>
    rw [Exec,eval]
    cases e : b.val p x <;> simp [Script.choose,e,u,v]
  | view a f g u v =>
    rw [Exec,eval]
    cases e : a.val p x <;> simp [Script.view,e,u,v]
  | left f u | right f u =>
    rw [Exec,eval]
    exact written_table (fun j _ _ => u (x,j) _ _) _ _ _
  | selectLeft f u | selectRight f u | selectBoth f u =>
    rw [Exec,eval]
    exact written_mask (fun j _ _ => u (x,j) _ _) _ _ _

theorem Plan.terminates (p : Bank m i K) (f : Plan m i K Γ A) (x : Γ) :
    ∃! out : A × Tape m i K, f.Exec p x out.1 out.2 := by
  refine ⟨((f.eval p x).value,(f.eval p x).tape),(f.exact p _ _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro out e
  obtain ⟨v,t⟩ := (f.exact p _ _ _).mp e
  exact Prod.ext v t

end
end FastLDMI.Locals
