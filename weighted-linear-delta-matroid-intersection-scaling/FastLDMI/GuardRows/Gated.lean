import FastLDMI.GuardRows.Entry
import FastLDMI.DTree.Blocks
import FastLDMI.DTree.Climb

/-! Implement the tight reindexed contact using one guarded read. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable [Field K]

def gated (e : U → V) (q : V → ℤ) (r : V → Line V K) :
    Option U → Option U → Result K
  | some i,some j =>
    let x := e i
    let y := e j
    if q x + q y = 0 then
      let a := read r x y
      ⟨a.val,a.time+25⟩
    else ⟨0,32⟩
  | _,_ => ⟨0,32⟩

theorem gated_eq (e : U → V) (q : V → ℤ) (r : V → Line V K) :
    gated e q r = DTree.Tag.gated e q (view r) := by
  funext i j
  cases i <;> cases j <;> try rfl
  simp only [gated,DTree.Tag.gated,read_eq,Pulse.cell_time,Pulse.cell_val]
  split <;> rfl

theorem crossed_contact (s : Tier.Traverse.Entry V K) (e : U → V)
    (r : V → Line V K) (h : view r = s.item.low.B) :
    gated e s.item.low.q r = DTree.Tag.contact (DTree.crossed s e) := by
  rw [gated_eq,h,DTree.crossed,DTree.Tag.contact_gated]

def cache [DecidableEq V] (v : DTree.Index V) (q : V → ℤ) (r : V → Line V K) :
    Result (Matrix V V K) :=
  let c := v.table fun i j => gated id q r (some i) (some j)
  ⟨Matrix.of c.value,c.cost+7⟩

theorem cache_eq [DecidableEq V] (v : DTree.Index V) (u : Arbor.Store V K)
    (r : V → Line V K) (h : view r = u.B) :
    cache v u.q r = DTree.Root.cache v u := by
  simp only [cache,gated_eq,h]
  rfl

end
end FastLDMI.GuardRows
