import NR15.Flag.BayBeat
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N i j k l n m o t : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q r s : Slot x} {c d : Bool}

open NR15.Tier
variable {pick : Slot x → Fin N}


/-- Child choices on the active path must include previous slots. -/
def Linked (p : Level.Sound N x) (q : Slot x) (pick : Slot x → Fin N) :=
  ∀ r s, under p q r → line p r s → pick r = hub p s

def initialArea (p : Level.Sound N x) (pick : Slot x → Fin N) (r : Slot x) (d : Bool) :=
  if d then Fold.Core p r else Fold.Cell p r (pick r)
def finalArea (p : Level.Sound N x) (r : Slot x) (d : Bool) :=
  if d then Body p r else Fold.Core p r

def region (p : Level.Sound N x) (q : Slot x) (pick : Slot x → Fin N) (n : ℕ) :=
  if n < finish p q then initialArea p pick (slotAt p q n) (paleAt p q n)
  else Body p q

theorem linked_cell (w : Linked p q pick) (e : under p q r) (f : line p r s) :
    Fold.Cell p r (pick r) = Body p s := by
  rw [w _ _ e f]
  ext j
  rw [Fold.Cell,mem_filter,← f.1.1,← in_body]
  exact ⟨And.right,fun h => ⟨f.1.2 h,h⟩⟩

theorem finalArea_last (p : Level.Sound N x) (r : Slot x) :
    finalArea p r (late r) = Body p r := by
  simp only [finalArea,late,decide_eq_true_eq]
  split
  · rfl
  rename_i h
  rw [Fold.Core,Body,le_antisymm (depth p r) (not_lt.mp h)]

theorem Beat.initialArea (b : Beat p q r d i) (pick : Slot x → Fin N) :
    region p q pick i = Ridge.initialArea p pick r d := by
  rw [region,if_pos b.bound,b.loc,b.phase]

theorem Beat.finalArea (b : Beat p q r d i) (w : Linked p q pick) :
    region p q pick (i+1) = Ridge.finalArea p r d := by
  have t := b.bound
  rcases (show i+1 ≤ finish p q from t).lt_or_eq with j|j
  · have m := actual j
    rw [m.initialArea]
    rcases m.locate_prev (Nat.succ_pos _) with ⟨g,y⟩|⟨g,s,u,y⟩
    · have e := b.unique y
      rw [g,e.1,e.2]
      rfl
    have e := b.unique y
    rw [g,e.1,e.2,finalArea_last]
    exact linked_cell w m.sub u
  have h := end_beat (under.self p q)
  rw [← j,Nat.add_sub_cancel] at h
  have e := b.unique h
  rw [region,if_neg (by omega),e.1,e.2,finalArea_last]

theorem step_le (w : Linked p q pick) (i : ℕ) :
    region p q pick i ⊆ region p q pick (i+1) := by
  by_cases t : i < finish p q
  · obtain ⟨r,d,b⟩ := exists_beat t
    rw [b.initialArea,b.finalArea w]
    cases d
    · exact filter_subset _ _
    exact shrink p r
  rw [region,region,if_neg t,if_neg (by omega)]

theorem region_le (w : Linked p q pick) (v : i ≤ j) :
    region p q pick i ⊆ region p q pick j :=
  (monotone_nat_of_le_succ (f:=region p q pick) (step_le w)) v

end NR15.Flag.Aux.Ridge
