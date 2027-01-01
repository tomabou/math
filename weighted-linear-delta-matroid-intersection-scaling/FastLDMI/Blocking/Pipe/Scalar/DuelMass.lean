import FastLDMI.Blocking.Pipe.Scalar.ChoiceMass

/-! A choice inherits at most the sum of the child answer sizes plus twice its own transcript length. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

variable (A : I → I → K) (T L : Finset I) (ord : I → X) (ψ : I → I)

theorem duel_mass (p : DuelLog I X K) (m : Memo X I K) (s : Sides I) :
    debt (p.eval A T L ord ψ m s).2 ≤ mass p.answers + 2*p.strokes.length := by
  induction p generalizing m s with
  | same _ _ | empty _ _ =>
    simp only [DuelLog.eval,seal_debt]
    exact Nat.zero_le _
  | proxy a b u v i j d =>
    simp only [DuelLog.eval,DuelLog.answers,DuelLog.strokes,List.length_cons,seal_debt,path_debt]
    have h := relay_mass L ord u v i j d m
    omega
  | flat a b w z =>
    simp only [DuelLog.eval,DuelLog.answers,DuelLog.strokes,List.length_cons,seal_debt,flat_debt]
    have h := flat_mass L ord z (insertFresh m w)
    omega
  | early a b f d ih =>
    simp only [DuelLog.eval,DuelLog.answers,DuelLog.strokes,List.length_cons,seal_debt]
    have h := ih (f.load m) (f.first T ψ s)
    have t := lift_debt f A T L ψ (d.eval A T L ord ψ (f.load m) (f.first T ψ s))
    omega
  | again a b f d k _ ih =>
    let u := d.eval A T L ord ψ (f.load m) (f.first T ψ s)
    let W := match u.2 with
      | .loss V => V
      | .win _ => ∅
    have h := ih u.1 (f.second s W)
    have t := unwind_debt f L s W (k.eval A T L ord ψ u.1 (f.second s W))
    simp only [DuelLog.eval,DuelLog.answers,DuelLog.strokes,List.length_cons,
      List.length_append,mass_append,seal_debt]
    refine t.trans ?_
    omega

theorem packet_mass (p : PacketLog I X K) (m : RecordState I X K) :
    debt (p.eval A T L ord m).2 ≤ mass p.answers + 2*p.strokes.length := by
  cases p with
  | skip => exact Nat.zero_le _
  | play j d =>
    simp only [PacketLog.eval,PacketLog.answers,PacketLog.strokes,List.length_cons,PacketLog.repaint]
    have h := duel_mass A T L ord m.2 d (PacketLog.putPacket m.1 j) (∅,∅)
    omega

theorem run_mass (ps : List (PacketLog I X K)) (m : RecordState I X K) :
    mass (runPackets A T L ord ps m).2 ≤
      mass (ps.flatMap PacketLog.answers) + 2*(ps.flatMap PacketLog.strokes).length := by
  induction ps generalizing m with
  | nil => simp [runPackets]
  | cons p ps ih =>
    have h := ih (p.eval A T L ord m).1
    have t := packet_mass A T L ord p m
    simp only [runPackets,List.flatMap_cons,List.length_append,mass_cons,mass_append]
    omega

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
