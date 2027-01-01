import FastLDMI.CounterAudit.Root
import FastLDMI.Window.Epoch.Travel

/-! Signed durations undergo a comparison before conversion to an epoch length. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding

/-- A signed comparison comes before any loop count is formed. The Boolean
is reused to select the procedure, so the duration is examined only once. -/
def window (n : ℕ) (u : ℤ) : Evaluation (Bool × ℕ) :=
  let top := n+1
  let within := decide (u ≤ (top : ℤ))
  let d := clip (if within then u else top)
  ⟨(within,d.value),[.load,.literal,.arithmetic,.index,.load,.compare,.branch,.store] ++ d.events⟩

theorem window_ok (n : ℕ) (u : ℤ) :
    (window n u).Emits (decide (u ≤ ((n+1 : ℕ) : ℤ)),Epoch.stages n u) 12 := by
  refine ⟨Prod.ext rfl ?_,rfl⟩
  simp only [window,(clip_ok _).1,decide_eq_true_eq,Epoch.stages]
  split <;> omega

theorem window_bound (n : ℕ) (u : ℤ) :
    (window n u).value.2 ≤ n+1 ∧
    (search (window n u).value.2 (window n u).value.2).events.length ≤ 4+12*(n+1) := by
  have h : (window n u).value.2 ≤ n+1 := by
    rw [(window_ok n u).1]
    exact min_le_right _ _
  exact ⟨h,(counted_root _).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 12 h) 4)⟩

variable [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def choose (v : Axis V) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Arbor.Store V K)
    (g : Bool × ℕ) :=
  if g.1 then Epoch.short v (v.sum v) β h mate owner F t c g.2 x
  else Epoch.long v (v.sum v) β h mate owner F t c u x

theorem choose_ok (v : Axis V) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Arbor.Store V K) :
    choose v β h mate owner F t c u x (window v.len u).value =
      Epoch.select v β h mate owner F t c u x := by
  rw [(window_ok _ _).1]
  simp only [choose,Epoch.select,Epoch.stages,decide_eq_true_eq]
  split
  · rw [min_eq_left (show u.toNat ≤ v.len+1 by omega)]
  rfl

/-- The remaining 68 wrapper ticks stay assigned to the original call,
including retagging the width and passing the data to the chosen routine. -/
def travel (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Arbor.Store V K) :
    Result (Epoch.Output V K) :=
  let g := window v.len u
  let j := search g.value.2 g.value.2
  let q := choose v β (Nat.succ_pos j.value) mate owner F t c u x g.value
  ⟨q.value,j.events.length+q.cost+(g.events.length+68)⟩

theorem travel_ok (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Arbor.Store V K) :
    travel v β mate owner F t c u x = Epoch.travel v β mate owner F t c u x := by
  unfold travel
  dsimp only
  rw [choose_ok,(window_ok v.len u).2]
  let run (k j : ℕ) :=
    let q := Epoch.select v β (Nat.succ_pos k) mate owner F t c u x
    (⟨q.value,j+q.cost+80⟩ : Result (Epoch.Output V K))
  let d := (window v.len u).value.2
  let d' := Epoch.stages v.len u
  have z : d = d' := congrArg Prod.snd (window_ok v.len u).1
  have a := search_ok d d
  have u₁ : (search d d).value = (Flight.lookup d' d').value :=
    a.1.trans (congrArg (fun j => (Flight.lookup j j).value) z)
  have u₂ : (search d d).events.length = (Flight.lookup d' d').cost :=
    a.2.trans (congrArg (fun j => (Flight.lookup j j).cost) z)
  exact congrArg₂ run u₁ u₂

end
end FastLDMI.CounterAudit
