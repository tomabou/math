import FastLDMI.Blocking.Pipe.Tier.WideBatch

/-! The packet is a valid Schur correction on the ordinary axes, with exactly the selected width. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open Physical
open MM.Schur (eliminate)
namespace Shuttle
variable {x : Physical N K} {U : Finset (Fin N)} {A : Sq K N}

open Group

theorem append (θ : MM.Kernels)
    (x : Physical N K) (U : Finset (Fin N)) :
    (batch θ x U).value.1 = x.extend (batch θ x U).value.2.update := by
  simp only [batch,concat_value];rfl

theorem valid (v : MM.Schur.Good θ.wide) (l : Arrayed x A p q)
    (e : U.Nonempty) (r : Reg A U) (d : Below p U) :
    let pkt := (batch θ x U).value.2
    pkt.size = U.card ∧ Physical.Valid x A pkt.index pkt.update ∧
    Pivot A U (Patch.corrected A pkt) := by
  let F := (flags U).value
  let h := (compact F).value
  have j := MM.Schur.compact_chosen F
  have y : MM.Schur.mask F = U := flags_value _
  have t := j.card.trans (congrArg Finset.card y)
  have z : x.Own h.index := by
    intro i k
    exact l.originals _ (d _ (y ▸ (j.range _).mpr ⟨k,rfl⟩)) _
  have b₀ := Physical.action_valid l.rep z j
    (t.symm ▸ card_pos.mpr e) v (y.symm ▸ r)
  have s₀ := b₀.swap j
  rw [y] at s₀
  have o : 0 < (compact (flags U).value).value.size := t.symm ▸ card_pos.mpr e
  simp only [batch,make_same v o]
  exact ⟨t,b₀,s₀⟩

theorem flipped (v : MM.Schur.Good θ.wide) (l : Arrayed x A p q)
    (u : Alt A) (e : U.Nonempty) (r : Reg A U) (d : Below p U)
    (h : x.table.pending.length+U.card ≤ q) :
    Flipped A U p q x (batch θ x U).value.1 (batch θ x U).value.2 := by
  obtain ⟨t,k,z⟩ := valid (θ:=θ) v l e r d
  have z₀ : Pivot A (MM.Schur.mask (flags U).value) (Patch.corrected A (batch θ x U).value.2) := by rwa [flags_value]
  rw [append]
  refine ⟨l,⟨l.originals,?_,k.holds⟩,rfl,t,k,MM.Schur.pivot_alt u (by rwa [flags_value]) z₀,z⟩
  simp only [Physical.extend,Buffer.add,List.length_append,k.count,t]
  omega




end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
