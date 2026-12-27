import GeneralMatching.Program
import Near.StageGrades

/-!
# Arithmetic safety of the general-graph program

The procedure checks the actual syntax of the general-graph algorithm.
The two hypotheses used during generation describe the recursively
compiled stages and forest. Both are discharged below for every plan.
-/
namespace GM.Bits
open WM WM.Bits WM.Bits.Interfaces

local infixr:62 " ⋄ " => Grade.pair

/-- In each output record the three natural fields have rank at most
one, and the weight is copied from the input. -/
def recordRank : Grade := Grade.leaf 1 ⋄ Grade.leaf 1 ⋄ Grade.leaf 1 ⋄ Grade.bot

/-- Ranks for the two copies of the scratch tables, the command output
and the unchanged random streams. -/
def resultRank : Grade :=
  let bank := (Grade.bot ⋄ recordRank ⋄ recordRank ⋄ recordRank) ⋄ Grade.bot
  (recordRank ⋄ recordRank) ⋄ bank ⋄ bank

def Certificate : Prop :=
  ∀ (t : Near.Plan) (H : ℕ) [Data (Chain.Params t.H)] [Data (Chain.State t.H)]
    [Data (Wire.Bank ℝ t.H)], StageInv t.D t.J t.H Grade.bot Grade.bot →
    ForestInv t.H Grade.bot →
    SafeM (GM.program t H) Grade.bot resultRank

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
set_option Elab.async false in
run_meta do
  NearProof.generate ``Certificate `GM.Bits.checked 2

theorem certified (t : Near.Plan) (H : ℕ) :
    SafeM (GM.program t H) Grade.bot resultRank := by
  obtain ⟨dp,ds,hi⟩ := stage t.D t.J t.H
  obtain ⟨db,hf⟩ := forest t.H
  exact @checked t H dp ds db hi hf

end GM.Bits
