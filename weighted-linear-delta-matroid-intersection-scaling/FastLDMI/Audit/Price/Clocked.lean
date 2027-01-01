import FastLDMI.Audit.Price.Actual
import FastLDMI.Audit.Price.Range

/-! # End-to-end numerical histories at the original skew input and physical time -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Core n x y K}
open Global.Concrete
variable {f : Forest (seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Prices}

def Inner (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (f : Forest (seat n x y q)) (l : List (Page q)) : Prop :=
  let P := problem J
  let A := matrix P
  let h := Logger.room (labels n x y)
  ∃ c : Costs n x y, (∀ j, values P j = (c j : ℚ)) ∧
    ∃ b log, Scaling.DigitSteps.execute
      (Scaling.Driver.optimizer (Raw.routines h q)) (A,q.n,c) b log ∧
      control (forget f) = keys log ∧
      Recorded h q A l (A,q.n,c) b (Scaling.DigitSteps.ticks log) ∧
      Checked q (maxWeight J) l ∧ List.Forall₂ (Matches h) (keys log) l ∧
      s = Reduction.output J (decodeBits P b) ∧
      CallTree.total f = Reduction.duration J (decodeBits P b)
        (History.finish P b (22+Scaling.DigitSteps.ticks log+1))

theorem Inner.single {l' : List (Page q)} (bank : Covered q v k)
    (a : Inner J s f l) (b : Inner J s f l') : l = l' := by
  obtain ⟨c,e,_,_,_,_,r,_⟩ := a
  obtain ⟨d,g,_,_,_,_,p,_⟩ := b
  have h : c = d := funext fun i => Int.cast_injective ((e i).symm.trans (g i))
  subst d
  exact canonical bank r p

theorem Inner.project (r : Inner J s f l) :
    Checked q (maxWeight J) l ∧ segments f = l.map sectionOf := by
  obtain ⟨_,_,_,_,_,e,_,u,w,_⟩ := r
  refine ⟨u,segments_eq ?_⟩
  rw [e]
  exact w

theorem gather (ok : Appropriate n x y q) (h : IsSkew J)
    (r : Body (seat n x y q) J s f) : ∃! l, Inner J s f l := by
  obtain ⟨v,k,bank⟩ := ok.coverage
  obtain ⟨d,rate⟩ := ok.rating
  let t := Logger.room (labels n x y)
  have room : 2 * labels n x y + 2 ≤ rows (labels n x y) := le_rfl
  obtain ⟨_,c,e,z,a⟩ := History.skew bank t room (by decide : 64 ≤ 256)
    (by decide) ok.dimension rate h
  obtain ⟨b,u,⟨l',⟨rec',_⟩,_⟩,out,clock⟩ := (a s (CallTree.total f)).mp (r.exec h)
  obtain ⟨y,log,run,eq⟩ := core_outer ok e r
  have fits : ∀ i, (c i).natAbs ≤ Scaling.sourceBound q.n (maxWeight J) := by
    intro i
    exact (z.bounded i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      rw [ok.dimension]
      exact Nat.le_mul_of_pos_left _ (by decide))) _)
  obtain ⟨l,⟨rec₀,checked,hits⟩,_⟩ :=
    actual bank room rate z.alternating ⟨_,z.all⟩ z.zeroBlock fits run
  have det := ((Global.det t q).functional bank.det t).deterministic
  obtain ⟨rfl,rfl⟩ :=
    (Scaling.Driver.optimizer (ordinary t q)).deterministic det rec₀.erase rec'.erase
  have full : Inner J s f l := ⟨c,e,_,log,run,eq,rec₀,checked,hits,out,clock⟩
  exact ⟨l,full,fun _ i => Inner.single bank i full⟩

end
end FastLDMI.Audit.Price
