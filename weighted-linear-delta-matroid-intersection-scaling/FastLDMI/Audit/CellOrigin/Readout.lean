import FastLDMI.Audit.CellOrigin.Descendant
import FastLDMI.Audit.CellOrigin.Copies
import FastLDMI.Canopy.Lookup

/-!
# From the replay table to a later paid canopy lookup

The only lookup branch that reads a prior event selects it by an ordinary
array index. Its history determines the shared table used in that branch.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Later

variable [DecidableEq K]

theorem chosen (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) (B : Matrix V V K)
    (r : Fin (k+1)) (i j : V) (a : Y.m i ≠ Y.m j) (b : r.val < k) :
    let p := Harvest.Code.lookup v s Y B r i j
    let z := s ⟨r.val,b⟩
    p.val = (Pulse.cell z.low.B i j).val ∧
      p.time = 35+(Pulse.cell z.low.B i j).time := by
  simp only [Harvest.Code.lookup,bind_val,bind_time,ref_val,ref_time,Pulse.read,Pulse.equal,
    test_val,test_time,decide_eq_true_eq,if_neg a,restrict_val,restrict_time,
    dif_pos b,Pulse.cases,cell_time]
  exact ⟨trivial,trivial⟩

variable [Fintype V]

theorem fetched {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {n t : ℕ} (h : History d X initial n x t)
    (r : Fin ((unroll d (base X x)).val.2.length+1)) (i j : V)
    (apart : (unroll d (base X x)).val.1.m i ≠ (unroll d (base X x)).val.1.m j)
    (within : r.val < (unroll d (base X x)).val.2.length) :
    let a := (unroll d (base X x)).val
    let s := (Pulse.vector a.2).val
    let o := s ⟨r.val,within⟩
    let p := Harvest.Code.lookup d s a.1 (base X x).B r i j
    Stored o.low initial ∨
    ∃ k u y, k < n ∧ u+7 ≤ t ∧ History d X initial k y u ∧
      o.low = held X y ∧ p.val = (entry X y.m i j).value ∧
      35+1+(entry X y.m i j).events.length ≤ p.time := by
  let a := (unroll d (base X x)).val
  let s := (Pulse.vector a.2).val
  let o := s ⟨r.val,within⟩
  have e : o ∈ a.2 := by
    simp only [o,s,vector_val]
    exact List.get_mem _ _
  rcases event h o e with old|⟨k,u,y,l,b,g,jb⟩
  · exact .inl old
  refine .inr ⟨k,u,y,l,b,g,jb,?_⟩
  obtain ⟨v,w⟩ := chosen d s a.1 (base X x).B r i j apart within
  obtain ⟨f,t'⟩ := entry_exact X y.m i j
  constructor
  · refine v.trans ?_
    change (Pulse.cell o.low.B i j).val = _
    rw [jb,held_eq,f];rfl
  · rw [w,cell_time]
    omega

end Later

end
end FastLDMI.Audit.CellOrigin
