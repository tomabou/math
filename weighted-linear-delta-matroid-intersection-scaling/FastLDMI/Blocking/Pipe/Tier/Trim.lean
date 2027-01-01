import FastLDMI.Blocking.Pipe.Tier.Erase

/-! Compressed pivot equivalence for one success and for the union of any contiguous block of successes. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

namespace Latch
variable {s : Latch V}

namespace Sound
variable (a : s.Sound A W)
include a

theorem peel_all (x : Alt A) (m : Q ⊆ W) :
    Partial A W (s.paired (s.links Q)) A :=
  a.peel x (fun i u => (s.mem_links.mp u).2.1) (s.pairs_sub.trans m)

theorem trim_ok (x : Alt A) (m : Q ⊆ W) :
    Reg A (s.trim Q) ↔ Reg A Q := by
  rw [trim,(a.peel_all x m).reg (sdiff_subset_sdiff m Subset.rfl)]
  rw [union_sdiff_of_subset s.pairs_sub]

theorem partialPivot (x : Alt A) (m : Q ⊆ W) (b : Alt B) (u : Pivot A (s.trim Q) B) :
    Partial A W Q B := by
  have t : Partial A (W \ s.paired (s.links Q)) (s.trim Q) B :=
    ⟨x,b,sdiff_subset_sdiff m Subset.rfl,B,b,u,fun _ _ _ _ => rfl⟩
  have h := (a.peel_all x m).join t
  rwa [trim,union_sdiff_of_subset s.pairs_sub] at h

theorem available (p : Partial A W Q B) : s.Sound B (W \ Q) := by
  obtain ⟨C,c,k,r⟩ := p.valid
  refine ⟨a.toWell,?_⟩
  intro i m t v j h
  let y := LDMI.basis (K:=K) j
  let z := swapOn Q y (mv C y)
  have d := (mem_sdiff.mp m).2
  have e := (mem_sdiff.mp v).2
  have z₁ : Supp W z := by
    intro u g
    have n : u ∉ Q := fun l => g (p.sub l)
    have w : u ≠ j := fun l => g (l ▸ (mem_sdiff.mp h).1)
    simp [z,swapOn,n,y,LDMI.basis,w]
  have z₂ : mv A z i = z (s.arm i) := by
    rw [mv_sum _ z₁]
    have u := a.unit i (sdiff_subset m) t (sdiff_subset v)
    rw [sum_eq_single_of_mem (s.arm i) (sdiff_subset v),u _ (sdiff_subset v),if_pos rfl,one_mul]
    intro k g l
    rw [u _ g,if_neg l,zero_mul]
  have z₃ : mv A z = swapOn Q (mv C y) y := k.symm p.before c _
  rw [z₃,swapOn,if_neg d,(show z (s.arm i) = y (s.arm i) by simp [z,swapOn,e])] at z₂
  rw [←r i m j h]
  simpa [y,LDMI.basis,eq_comm] using z₂

end Sound

end Latch

end
end FastLDMI.Blocking.Tree.Tier
