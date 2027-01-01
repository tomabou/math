import FastLDMI.Audit.Guards.Core
import FastLDMI.Arms.DNS.Double

/-! # The procedure calls used in the branches of FastLDMI.Arms.DNS.doubled -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]

def doubledPath (B : Matrix V V K) (mate : V → V) (v : V) (l : List V)
    (n a : ℕ) (T : Seg V) : ControlFlow.Block (Seg V × List V) :=
  let c : List Scalar := [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,
          .read,.read,.read,.add,.mul,.read,.jump,.read,.write,.write]
  .use (.measured (threshold B mate v a l T)) fun p =>
    match p.2,n with
    | some u,_ => .finish (p.1,u) c
    | none,0 => .finish (p.1,[]) c
    | none,b+1 =>
      .use (.measured (doubled B mate v l b (2*a) p.1)) fun r =>
      .finish r c

theorem doubled_charged (B : Matrix V V K) (mate : V → V) (v : V) (l : List V)
    (n a : ℕ) (T : Seg V) :
    let z := doubled B mate v l n a T
    (doubledPath B mate v l n a T).run = ⟨z.result,z.time⟩ := by
  dsimp only
  rw [doubled.eq_def,doubledPath]
  simp only [ControlFlow.Block.run,Action.reply,Action.time]
  cases (threshold B mate v a l T).result.2 <;> cases n <;>
    simp only [ControlFlow.Block.run,Action.reply,Action.time,Nat.add_assoc]
  rw [Nat.add_comm (doubled ..).time]

end FastLDMI.Arms.DNS
