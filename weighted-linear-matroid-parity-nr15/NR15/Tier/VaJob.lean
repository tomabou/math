import NR15.Tier.VaWidth
/-! One local rectangular instance. Rows and columns after the physical
indices are reserved for the readouts immediately preceding pivots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}


abbrev Offer (F : Type) := Fold.Book F × Mem ℕ × Mem ℕ × Mem (Op F) × Grid F
def offer (X : Cabinet F) (K : Grid F) : Offer F :=
  (Fold.book X,Wave.queue X,Wave.priority (Level.directory X),Wave.schedule X,K)

def smallRows (x : Hand F) (t : Ids) := Deal.rows x + t.1 + 1
def smallCols (x : Hand F) (t : Ids) := 2*Deal.pairs x + smallRows x t

def origin (x : Hand F) (u : Offer F) (t : Ids) : Grid F :=
  rectangle (smallRows x t) (smallCols x t)
    fun i k => Wave.fetch (Level.count u.1.1) u.2.2.2.2 (axisAt x i) (axisAt x k)

def vector (x : Hand F) (v : Mem F) := tab 0 (2*Deal.pairs x) fun i => v (axisAt x i)
def scaledSide (x : Hand F) (b : Mem ℕ) (z : PartialMove.Side F) : PartialMove.Side F :=
  (b z.1,vector x z.2.1,vector x z.2.2)
def crop (x : Hand F) (b : Mem ℕ) (z : Op F) : Op F :=
  (scaledSide x b z.1,scaledSide x b z.2)
def scheme (x : Hand F) (u : Offer F) (t : Ids) (b : Mem ℕ) :=
  tab (Wave.nullOp F) t.1 fun i => crop x b (u.2.2.2.1 (t.2 i))

def readAt (u : Offer F) (t : Ids) (b : Mem ℕ) (r : ℕ) (i : ℕ) :=
  if i < r then (i,t.1)
  else (b (headAt u.1.2 (u.2.1 (t.2 (i-r)))),i-r)
def readR (x : Hand F) (u : Offer F) (t : Ids) (b : Mem ℕ) :=
  tab (0,0) (smallRows x t) (readAt u t b (Deal.rows x))
def readC (x : Hand F) (u : Offer F) (t : Ids) (b : Mem ℕ) :=
  tab (0,0) (smallCols x t) (readAt u t b (2*Deal.pairs x))
def build (x : Hand F) (u : Offer F) (t : Ids) (b : Mem ℕ) : PartialMove.Job F :=
  ((smallRows x t,smallCols x t),origin x u t,scheme x u t b,readR x u t b,readC x u t b)
def job (x : Hand F) (u : Offer F) := build x u (ticks x u.2.1) (back x)
def generate (x : Hand F) (u : Offer F) := solve (job x u)

theorem vector_at (a : Site x X ρ j f) (i : Axis x) (v : Mem F) :
    vector x v (number x i).val = v (f i).val := by
  rw [vector,tab_in _ _ (number x i).isLt,a.address]

theorem back_bound (a : Site x X ρ j f) (i : ℕ) (t : Ids) :
    back x i < smallCols x t := by
  by_cases h : ∃ k < 2*pairs x, axisAt x k = i
  · obtain ⟨k,y,rfl⟩ := h
    obtain ⟨s,u⟩ := (number x).surjective ⟨k,y⟩
    have e := a.address s
    rw [u] at e
    rw [show axisAt x k = _ from e,axis_back a]
    exact (number x s).isLt.trans_le (Nat.le_add_right ..)
  have e : back x i = 0 := Market.plant_miss _ _ _ _ _ _ (fun k m _ v => h ⟨k,m,v⟩)
  rw [e]
  exact lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)

theorem known (a : Site x X ρ j f) (u : Offer F) (t : Ids) :
    Known (scheme x u t (back x)) 0 (smallRows x t) (smallCols x t) := by
  intro i _
  rw [zero_add,scheme]
  by_cases e : i < t.1
  · rw [tab_in _ _ e]
    exact ⟨back_bound a _ _,back_bound a _ _⟩
  rw [tab_out _ _ (le_of_not_gt e)]
  have h : 0 < smallCols x t := lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)
  exact ⟨h,h⟩

end NR15.Tier.Deal.Mini
