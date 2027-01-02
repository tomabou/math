import NR53.ProbeValid
import NR53.FeedCost
import NR53.DoubleUntil

/-! Prepare the dimensions, edge caps and prices for each query in quadratic time in the number of row and tree indices. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Forest
open Finset Phase Locations Graph Front Ordinary
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m p n e M : I → ℕ} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℤ} {T : I → ℝ}
  {r : I → Request} {y : I → Plan} {x : I → PricedData F} {d f : I → Mem ℕ}
  {k : I → Key F}

theorem paid_planTo (q : Square n T) (mx : ∀ i, (r i).1.1 < n i)
    (ex : ∀ i, (r i).2.2.1.1+1 < n i) :
    Paid F (fun i => (r i,M i)) (fun i => planTo (r i) (M i)) T := by
  let m := fun i => (r i).1.1
  let t := fun i => (r i).2.2.1
  have ai := Paid.input (F:=F) (a:=fun i => (r i,M i)) (T:=T)
  have u := ai.fst
  have y := u.snd.snd.fst
  have c := ai.snd
  have g := (u.fst.fst.pair y).seq (paid_graph q mx ex)
  have l (i) : (t i).1 < n i := by unfold t; have := ex i; omega
  have v (i) : (graph (m i) (t i)).1 < n i := by
    rw [Describes.graph_size]; exact (Nat.succ_le_succ (count_le _)).trans_lt (ex i)
  have s := (g.pair (u.fst.fst.pair (y.fst.pair u.snd.snd.snd))).seq (paid_rules q v mx l)
  have b := (g.pair (y.pair (c.pair s.snd))).seq (paid_bounds q v l)
  have f := (u.fst.fst.pair (y.pair (g.pair b))).seq (paid_shift q (fun i => (mx i).le)
    v (fun i => (l i).le))
  exact (c.pair s.fst).pair (g.pair (s.snd.pair (b.pair f)))

/-! Each tested width costs at most a constant times that width plus one, multiplied by a single table pass. -/
section

abbrev CommonJob (F : Type) := Request × Key F

def spanTree (r : Request) := r.1.1 + r.2.2.1.1 + 2

def sheetArea (z : CommonJob F) :=
  aspect z.2.1.1 + (z.2.1.1.1.1+1:ℝ)*(z.1.1.1+1:ℝ)

def unitWork (z : CommonJob F) :=
  let l := spanTree z.1
  (l:ℝ)*l + z.1.1.2 + sheetArea z

omit [Field F] [DecidableEq F] in
theorem work_ready (z : I → CommonJob F) :
    Square (fun i => spanTree (z i).1) (fun i => unitWork (z i)) := by
  refine ⟨fun i => by unfold spanTree;omega,fun i => ?_⟩
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by unfold sheetArea aspect;positivity))

omit [DecidableEq F] [Field F] in
theorem box (z : CommonJob F) : sheetArea z ≤ unitWork z ∧
    (z.1.1.2:ℝ) ≤ unitWork z ∧
    (z.2.1.1.1.1:ℝ)*(z.1.1.1+1:ℝ) ≤ unitWork z := by
  have b : sheetArea z ≤ unitWork z := le_add_of_nonneg_left (by positivity)
  have d : 0 ≤ sheetArea z := by unfold sheetArea aspect;positivity
  refine ⟨b,(le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right d),?_⟩
  exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans (le_add_of_nonneg_left (zero_le_one.trans (aspect_bound _)))).trans b

def queryAt (z : CommonJob F) (M : ℕ) :=
  feeds z.1 (planTo z.1 M) z.2.1 z.2.2

end

/-! Public cap and tests for the adaptive common-width search. -/
def limitOf (z : CommonJob F) :=
  upper z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2.1

theorem paid_limitOf (z : I → CommonJob F) :
    Paid F z (fun i => limitOf (z i)) (fun i => unitWork (z i)) := by
  have q := work_ready z
  exact Paid.input.fst.seq (paid_upper (w:=fun i => (z i).1.2.2.2)
    (m:=fun i => (z i).1.1.1) (p:=fun i => (z i).1.1.2)
    (a:=fun i => (z i).1.2.1) (t:=fun i => (z i).1.2.2.1)
    q.budget (fun i => q.line i (by unfold spanTree;omega)) (fun i => (box _).2.1)
    (fun i => q.line i (by unfold spanTree;omega)))

end NR53.Forest
