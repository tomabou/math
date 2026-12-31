import NR53.RecallMinimum
import NR53.ReserveRankMap

/-! Probe each inserted direction once per possible opposite coordinate. The inner loop visits all axes for an inserted row and only rows for an inserted column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}
open Front

def inserted (c : Config F) (r : RankMap) (j : ℕ) :=
  oldAt c.1 j && r.1 j

def width (c : Config F) (r : RankMap) (j : ℕ) :=
  if inserted c r j then (if j < c.2.1 then c.2.2.1 else c.2.1) else 0

def probe (c : Config F) (j i : ℕ) :=
  edge c.1.1 i j - factorAt c.1 j * edge c.1.1 i (markAt c.1 j)

def candidate (c : Config F) (r : RankMap) (j i : ℕ) : Label :=
  if probe c j i = 0 then none else (r.2.1 j+2,j+2)

def update (c : Config F) (r : RankMap) (j : ℕ) (a : Mem Label) :=
  scan a (fun i b => store b i (sooner (b i) (candidate c r j i)))

def table (c : Config F) (r : RankMap) :=
  scan (fun _ => none) (fun j b => update c r j b (width c r j))

def tableWork (c : Config F) (r : RankMap) :=
  ∑ j ∈ range c.2.2.1, (width c r j+1)

theorem update_at (c : Config F) (r : RankMap) (j : ℕ) (a : Mem Label) (w i : ℕ) :
    update c r j a w i =
      if i < w then sooner (a i) (candidate c r j i) else a i := by
  induction w with
  | zero => simp [update,scan]
  | succ w ih =>
    change store (update c r j a w) w
      (sooner (update c r j a w w) (candidate c r j w)) i = _
    by_cases h : i = w
    · subst i
      rw [store_same,ih,ite_eq_right (lt_irrefl _),ite_eq_left (Nat.lt_succ_self _)]
    rw [store_other _ _ h,ih]
    exact if_congr (by omega) rfl rfl

theorem table_step (c : Config F) (r : RankMap) (j i : ℕ) :
    table c r (j+1) i = if i < width c r j then
      sooner (table c r j i) (candidate c r j i) else table c r j i :=
  update_at c r j (table c r j) _ _

/-! Every insertion probe contains two scalar edge reads plus the correction terms. Charge both loop bounds and every visited cell, including failed tests. -/
section
variable {c : X → Config F} {r : X → RankMap} {j₀ i₀ : X → ℕ}
  {x : J → X} {C : J → Config F} {A : J → RankMap}

theorem fixed_none : Fixed F (fun _ : X => none) :=
  (Fixed.num 0).pair (.num 0)

theorem fixed_inserted (u : Fixed F c) (v : Fixed F r) (a : Fixed F j₀) :
    Fixed F (fun x => inserted (c x) (r x) (j₀ x)) :=
  (fixed_oldAt u.fst a).both (v.fst.get a)

theorem fixed_width (u : Fixed F c) (v : Fixed F r) (a : Fixed F j₀) :
    Fixed F (fun x => width (c x) (r x) (j₀ x)) :=
  (fixed_inserted u v a).branch
    (.by_test (a.lt u.snd.fst) u.snd.snd.fst u.snd.fst) (.num 0)

theorem fixed_candidate (u : Fixed F c) (v : Fixed F r) (a : Fixed F j₀) (b : Fixed F i₀) :
    Fixed F (fun x => candidate (c x) (r x) (j₀ x) (i₀ x)) := by
  have e := (edge_cost u.fst.fst b a).sub ((factor_cost u.fst a).mul
    (edge_cost u.fst.fst b (mark_cost u.fst a)))
  exact .by_test e.isZero fixed_none (((v.snd.fst.get a).inc (.num 2)).pair (a.inc (.num 2)))

theorem paid_table (u : Paid F x C T) (v : Paid F x A T) (h : Budget T)
    (e : ∀ i, (tableWork (C i) (A i):ℝ) ≤ T i) :
    Paid F x (fun i => table (C i) (A i) (C i).2.2.1) T := by
  apply (u.pair v).seq
  let n := fun i => (C i).2.2.1
  let U := fun i j => (width (C i) (A i) j:ℝ)+1
  have b (i : J) : (∑ j ∈ range (n i), U i j) ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    simpa only [tableWork,U,n,Nat.cast_sum,Nat.cast_add,Nat.cast_one] using e i
  apply Paid.amortized (n:=n) (s:=fun i => table (C i) (A i)) (U:=U) h
    (fun _ _ _ => by simp [U]) 1 b Paid.input.fst.snd.snd.fst (fixed_none.empty.paid _ h)
  let W := ((Config F × RankMap) × ℕ) × Mem Label
  have a := Fixed.var (F:=F) (X:=W)
  have r := Fixed.var (F:=F) (X:=(W × ℕ) × Mem Label)
  have z := r.fst.fst.fst
  have l := fixed_candidate z.fst.fst z.fst.snd z.snd r.fst.snd
  have f := r.snd.put r.fst.snd (fixed_sooner (r.snd.get r.fst.snd) l)
  exact (fixed_width a.fst.fst.fst a.fst.fst.snd a.fst.snd).payScan a.snd f _
    (fun _ => by simp [U]) (fun _ => le_add_of_nonneg_right zero_le_one)

end

end NR53.Reserve.Recall
