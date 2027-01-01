import FastLDMI.Arms.TJ.Cull.Tables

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

def fulfill (o : Order I) (M : I → Symbol I K) (P : Script I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (a b k : I) (log : Trail I K) (tag : I × I) :
    Measured (Reply I K) :=
  let g := scan M A k o.axis.indices
  let y := log.score U (Pattern.trialSpace U a b) []
  let t := collect P tag y.result.bits
  let r := table o (advance M A J ψ U k g.result y.result.free) t.result
  ⟨r.result,g.time+y.time+t.time+r.time+steps [
    .read,.read,.read,.read,.read,.jump,.read,.read,.jump,.write,
    .write,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump]⟩

theorem fulfill_spec (o : Order I) (M : I → Symbol I K) (P : Script I K) (A J : Finset I)
    (ψ : I → I) (U : Finset I) (a b k : I) (log : Trail I K) (tag : I × I) :
    (fulfill o M P A J ψ U a b k log tag).result =
      Pattern.answer M P A J ψ U a b k log (scan M A k o.axis.indices).result tag ∧
    (fulfill o M P A J ψ U a b k log tag).time ≤
      14*P.size+140*log.nodes+56*Fintype.card I+49 := by
  have v := scan_paid o M A k
  let p := Pattern.trialSpace (K:=K) U a b
  let j := log.prune U p
  obtain ⟨u,h⟩ := Trail.score_spec U log p []
  have m : j.bits.length ≤ _ := log.bits_length U p
  obtain ⟨w,n⟩ := collect_spec P tag j.bits
  obtain ⟨e,q⟩ := advance_spec o M A J ψ U k (scan M A k o.axis.indices).result j.free
    (select (P.deck [] tag) j.bits)
  rw [fulfill]
  dsimp only
  unfold p at u h
  rw [u]
  simp only [Trail.stack,List.append_nil]
  unfold j p at w e
  rw [w,e]
  refine ⟨rfl,?_⟩
  change _+20 ≤ _
  unfold j p at q n m
  omega

end Pay

end Cull

end
end FastLDMI.Arms.TJ
