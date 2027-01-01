import FastLDMI.Blocking.Pipe.Series.Granted

/-! The two source axes of a winning support are obtained from an explicit linear mask intersection and compaction. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

open MM.Schur


def chosenTwo (u : Fin N) (f : MM.Schur.Selection N) : Fin N × Fin N :=
  if h : 1 < f.size then (f.index ⟨0,Nat.zero_lt_of_lt h⟩,f.index ⟨1,h⟩) else (u,u)

theorem chosenTwo_ok (u : Fin N) (f : MM.Schur.Selection N)
    (a : Function.Injective f.index) (b : f.size = 2)
    (r : ∀ i, i ∈ S ↔ ∃ j, f.index j = i) :
    S = {(chosenTwo u f).1, (chosenTwo u f).2} ∧
      (chosenTwo u f).1 ≠ (chosenTwo u f).2 := by
  have h : 1 < f.size := by omega
  simp only [chosenTwo,dif_pos h]
  constructor
  · ext i
    rw [r,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      rcases (show j.val=0 ∨ j.val=1 by omega) with t|t
      · exact Or.inl (congrArg f.index (Fin.ext t))
      exact Or.inr (congrArg f.index (Fin.ext t))
    exact fun g => g.elim (fun m => ⟨_,m.symm⟩) (fun m => ⟨_,m.symm⟩)
  intro e
  exact Nat.zero_ne_one (congrArg Fin.val (a e))

def corners (S P : Finset (Fin N)) (u : Fin N) :=
  let a := meet P S
  let b := flags a.value
  let f := compact b.value
  let v := chosenTwo u f.value
  Result.mk v (callWith 2+a.cost+callWith 1+b.cost+callWith 1+f.cost+fields 2+
    test1+2*fetch1+produce 2)

theorem corners_ok (p : (P ∩ S).card = 2) (u : Fin N) :
    P ∩ S = {(corners S P u).value.1, (corners S P u).value.2} ∧
      (corners S P u).value.1 ≠ (corners S P u).value.2 := by
  have a := compact_chosen (flags (P ∩ S)).value
  have b := a.card
  have r := a.range
  rw [flags_value,p] at b
  simp only [flags_value] at r
  simp only [corners,meet_eq]
  exact chosenTwo_ok _ _ a.injective b r

theorem corners_time (p : (P ∩ S).card = 2) (u : Fin N) :
    (corners S P u).cost ≤ 50*N+200 := by
  have b := (compact_chosen (flags (P ∩ S)).value).card
  rw [flags_value,p] at b
  have a := Physical.compact_local (flags (P ∩ S)).value
  rw [b] at a
  simp only [corners,meet_eq,flags_time]
  scalar_charges

end Archive

end
end FastLDMI.Blocking.Tree
