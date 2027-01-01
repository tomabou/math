import FastLDMI.Execution.Stored.Record

/-! # Recovering the complete stored value and both compiled closures -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}

variable {w : Cache.Memory V W K}

theorem entryAt (s : CellAudit.Stored σ w) (i : V) (j : ℕ) :
    ∃ u : Option (Recipe V W K), u.map (Recipe.item σ) = w.2.2.1 i j := by
  cases h : w.2.2.1 i j with
  | none => exact ⟨none,rfl⟩
  | some a =>
    obtain ⟨e,m⟩ := recipe_of_origin (s i j a h)
    exact ⟨some e,congrArg some m⟩

theorem represent {l : ℕ} (s : CellAudit.Stored σ w) (b : ClosedAt l w) :
    ∃ c : Contents V W K, c.width = l ∧ c.value σ = w := by
  choose f h using fun i (j : Fin l) => entryAt s i j.val
  let c : Contents V W K :=
    ⟨l,w.1,(fun i j => w.2.1 i j.val),f,w.2.2.2.1,w.2.2.2.2⟩
  refine ⟨c,rfl,Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
  · funext i j
    by_cases e : j < l
    · simp only [Contents.value,c,dif_pos e]
    · simp only [Contents.value,c,dif_neg e,(b i j (Nat.le_of_not_gt e)).1]
  · funext i j
    by_cases e : j < l
    · simp only [Contents.value,c,dif_pos e,h]
    · simp only [Contents.value,c,dif_neg e,(b i j (Nat.le_of_not_gt e)).2]

theorem representable_iff (σ : Slate.Solver K) (w : Cache.Memory V W K) :
    (∃ c : Contents V W K, c.value σ = w) ↔
    CellAudit.Stored σ w ∧ ∃ l, ClosedAt l w := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.sound σ,c.width,c.closed σ⟩
  · rintro ⟨s,_,b⟩
    obtain ⟨c,_,e⟩ := represent s b
    exact ⟨c,e⟩

end
end FastLDMI.Saved
