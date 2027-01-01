import FastLDMI.Audit.BlockFrame.Bounds

/-! The actual row procedures. In the maximum call the stored terminal list is supplied by Maximum.list. Neither the list nor the cache is rebuilt here. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

variable [Field K] [DecidableEq T] [DecidableEq I]
  (v : Index (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)

def root (x : Root.Ends T) :=
  blocks B Index.bools v (.corner x) (.rows x)

def maximum (s : Finset T) (a : Index s) :=
  blocks B a v (.square s) (.side s)

theorem root_eq (x : Root.Ends T) :
    (root v B x).result = Root.frame v x B := by
  unfold root
  rw [blocks_result,square_result B Index.bools (.corner x) rfl,
    side_result B Index.bools (.rows x) v rfl]
  simp only [corner_cell,rows_cell]
  rfl

theorem maximum_eq (s : Finset T) (a : Index s) :
    (maximum v B s a).result = Maximum.frame v a (Maximum.atTerminal I s) B := by
  unfold maximum
  rw [blocks_result,square_result B a (.square s) rfl,side_result B a (.side s) v rfl]
  simp only [square_cell,side_cell]
  rfl

theorem root_cost (x : Root.Ends T) :
    (root v B x).trace.length = 268+74*v.len := by
  rw [root,exact_cost _ _ _ _ _ rfl rfl,show Index.bools.len = 2 from rfl]
  unfold total
  ring

theorem maximum_cost (s : Finset T) (a : Index s) :
    (maximum v B s a).trace.length = total a.len v.len :=
  exact_cost B a v (.square s) (.side s) rfl rfl

end
end FastLDMI.Audit.BlockFrame
