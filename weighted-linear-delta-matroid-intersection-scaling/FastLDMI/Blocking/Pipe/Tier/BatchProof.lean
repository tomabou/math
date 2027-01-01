import FastLDMI.Blocking.Pipe.Tier.Batch

/-! Exact factor identities and capacity bounds for an appended update. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}


namespace Tall
open Group
variable {u : Square N K} {E : MM.Seed} {f : Fin k → Fin N} {c₀ : ℕ}
  {x : Physical N K} {s : Latch (Fin N)} {p : ℕ} {m₀ : Flags N}

theorem append (θ : MM.Kernels) (E : MM.Seed) (b a : ℕ)
    (x : Physical N K) (U : Finset (Fin N)) :
    (batch θ E b a x U).value.1 = x.extend (batch θ E b a x U).value.2.update := by
  simp only [batch,concat_value];rfl

theorem valid (v : Quick θ E b N q a C) (l : Arrayed x A p q)
    (e : U.Nonempty) (r : Reg A U) (d : Below p U) :
    let pkt := (batch θ E b a x U).value.2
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
    (t.symm ▸ card_pos.mpr e) v.full.square (y.symm ▸ r)
  have s₀ := b₀.swap j
  rw [y] at s₀
  simp only [batch,make_same v l.room]
  exact ⟨t,b₀,s₀⟩

theorem flipped (v : Quick θ E b N q a C) (l : Arrayed x A p q)
    (u : Alt A) (e : U.Nonempty) (r : Reg A U) (d : Below p U)
    (h : x.table.pending.length+U.card ≤ q) :
    Flipped A U p q x (batch θ E b a x U).value.1 (batch θ E b a x U).value.2 := by
  obtain ⟨t,k,z⟩ := valid v l e r d
  have z₀ : Pivot A (MM.Schur.mask (flags U).value) (Patch.corrected A (batch θ E b a x U).value.2) := by rwa [flags_value]
  rw [append]
  refine ⟨l,⟨l.originals,?_,k.holds⟩,rfl,t,k,MM.Schur.pivot_alt u (by rwa [flags_value]) z₀,z⟩
  simp only [Physical.extend,Buffer.add,List.length_append,k.count,t]
  omega


end Tall

end
end FastLDMI.Blocking.Tree.Tier
