import FastLDMI.Arms.TJ.Cull.Columns

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

/-- Two tests on the class array distinguish the surviving roots from
other ordinary positions. Off the ordinary set, the activity bit is read
directly from J. -/
def idle (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I) : Measured (Bool × K) :=
  ⟨(decide (i ∈ live A J ψ ∩ U),1),steps [
    .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
    .read,.jump,.read,.jump,.write,.write]⟩

def advance (M : I → Symbol I K) (A J : Finset I) (ψ : I → I) (U : Finset I)
    (k : I) (z : Option I) (b : Bool) (i : I) : Measured (Bool × K) :=
  ⟨(decide (i ∈ Pattern.remain (live A J ψ) U k b),byRoot M ψ k z i),
    steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.jump,.write,.write,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,
      .read,.mul]⟩

theorem idle_spec (o : Order I) (A J : Finset I) (ψ : I → I) (U : Finset I)
    (l : List (Label I K)) :
    (table o (idle A J ψ U) l).result = plain A J ψ U l ∧
    (table o (idle A J ψ U) l).time ≤ 28*Fintype.card I+10 :=
  table_spec (n:=16) o l _ _ (fun _ => ⟨⟨of_decide_eq_true,decide_eq_true⟩, rfl,le_rfl⟩)

theorem advance_spec (o : Order I) (M : I → Symbol I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (k : I) (z : Option I) (b : Bool)
    (l : List (Label I K)) :
    (table o (advance M A J ψ U k z b) l).result =
      ⟨l,Pattern.remain (live A J ψ) U k b,byRoot M ψ k z⟩ ∧
    (table o (advance M A J ψ U k z b) l).time ≤ 44*Fintype.card I+10 :=
  table_spec (n:=32) o l _ _ (fun _ => ⟨⟨of_decide_eq_true,decide_eq_true⟩, rfl,le_rfl⟩)

def solo (o : Order I) (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I)
    (P : Script I K) (tag : I × I) : Measured (Reply I K) :=
  let t := collect P tag [decide (i ∈ U)]
  let q := table o (idle A J ψ U) t.result
  ⟨q.result,t.time+q.time+steps [.read,.read,.jump,.write,.write,.jump,.read,.jump]⟩

theorem solo_spec (o : Order I) (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I)
    (P : Script I K) (tag : I × I) :
    (solo o A J ψ U i P tag).result = plain A J ψ U
      (select (P.deck [] tag) [decide (i ∈ U)]) ∧
    (solo o A J ψ U i P tag).time ≤ 14*P.size+28*Fintype.card I+54 := by
  obtain ⟨h,g⟩ := collect_spec P tag [decide (i ∈ U)]
  obtain ⟨v,q⟩ := idle_spec o A J ψ U (select (P.deck [] tag) [decide (i ∈ U)])
  simp only [List.reverse_singleton,List.length_singleton] at h g
  rw [solo]
  dsimp only
  rw [h,v]
  refine ⟨rfl,?_⟩
  change _+8 ≤ _
  omega

end Pay

end Cull

end
end FastLDMI.Arms.TJ
