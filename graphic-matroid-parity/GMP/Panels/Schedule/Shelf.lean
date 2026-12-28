import GMP.Panels.Schedule.Archive
import GMP.Capped.Laws
import GMP.Panels.Schedule.Budget
import GMP.Panels.FrozenChart
import GMP.Panels.Word.Directed
import GMP.Time.Search.Lineage

/-!
# Dispatch and accounting for the five realizations of a batch

The outer table call freezes the previous HI round, keeps a copy of
the input, and selects the appropriate checked program using the two
scalar policy fields. The resulting mask is returned to the caller.

A separate constant and logarithm exponent may first be proved for
each specialization. The last lemmas produce a single program and a
uniform price bound valid for every reduced graph.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

abbrev Request := GMP.Input × Kernel.Feed
abbrev Body := Code Request Kernel.Answer

/-- All five implementations are fixed in advance, before the graph size is known. -/
structure Programs where
  short : Body
  pair : Body
  third : Body
  plain : Body
  packed : Body

namespace Programs

variable (p : Programs)

def select (r : Params) : Body :=
  if r.2.2.1 = 0 then p.short else
  if r.2.2.1 = 1 then p.pair else
  if r.2.2.1 = 2 then p.third else
  if r.2.2.2 then p.packed else p.plain

def dispatch (z : Request) : Run Kernel.Answer :=
  let r := z.2.1.1
  branch (Cost.eq r.2.2.1 0) (fun _ => p.short.run z) (fun _ =>
    branch (Cost.eq r.2.2.1 1) (fun _ => p.pair.run z) (fun _ =>
      branch (Cost.eq r.2.2.1 2) (fun _ => p.third.run z) (fun _ =>
        branch (ret r.2.2.2) (fun _ => p.packed.run z) (fun _ => p.plain.run z))))

theorem dispatch_checked : Checked Bit p.dispatch := by
  certify_cost [p.short.checked,p.pair.checked,p.third.checked,p.packed.checked,p.plain.checked]

theorem dispatch_spec (z : Request) :
    let q := (p.select z.2.1.1).run z
    (p.dispatch z).1 = q.1 ∧ (p.dispatch z).2 ≤ q.2+7 := by
  cases b : z.2.1.1.2.2.2 <;>
    simp only [dispatch,select,branch,Cost.eq,ret,decide_eq_true_eq,b,Bool.false_eq_true,
      ite_true,ite_false] <;>
    split_ifs <;> exact ⟨rfl,by omega⟩

end Programs

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

abbrev Snapshotter := Code (ℕ × GMP.Outer.Board) (GMP.Outer.Board × Frozen.Archive)
abbrev Entry := Params × GMP.Outer.Board
abbrev Delivery := (Params × Bool) × GMP.Outer.Board × Frozen.Archive

def epsilon (r : Params) := decide (2 ≤ r.2.2.1)

/-- Retrieve the frozen chart at radius k and keep the policy record. -/
def begin (q : Snapshotter) (z : Entry) : Run Delivery :=
  Cost.bind (Cost.div z.1.1 2) fun k =>
  Cost.bind (Cost.le 2 z.1.2.2.1) fun b =>
  frame q.run ((z.1,b),k,z.2)

theorem begin_checked (q : Snapshotter) : Checked Bit (begin q) := by
  have mk : Move Bit (fun z : (Entry × ℕ) × Bool =>
      ((z.1.1.1,z.2),z.1.2,z.1.1.2)) := by certify_cost
  have x : Expr Bit (fun z : Entry => Cost.div z.1.1 2) := by certify_cost
  have y : Expr Bit (fun z : Entry × ℕ => Cost.le 2 z.1.1.2.2.1) := by certify_cost
  exact Checked.bind x (.bind y (.input mk (.frame q.checked)))

/-- Prepare a second scalar-indexed copy of the graph for the setup
pass.  The original graph remains the property of the outer driver. -/
def preserve (z : Delivery) : Run (GMP.Input × Request) :=
  let out := Kernel.duplicate 0 z.2.1.1.2
  ((z.2.1.1,(z.2.1.1.1,out.1),z.1,z.2.1.2,z.2.2),out.2)

theorem preserve_checked : Checked Bit preserve := by
  have mv : Move Bit (fun z : Delivery × Array ℕ =>
      (z.1.2.1.1,(z.1.2.1.1.1,z.2),z.1.1,z.1.2.1.2,z.1.2.2)) := by certify_cost
  have first := Kernel.duplicate_checked (q := fun z : Delivery => z.2.1.1.2) 0
    (F := Bit) (by certify_cost) .index
  exact Checked.output first mv

def enter (p : Programs) (z : GMP.Input × Request) : Run GMP.Outer.Packet :=
  let y := p.dispatch z.2
  (((z.1,y.1.1),y.1.2),y.2)

theorem enter_checked (p : Programs) : Checked Bit (enter p) := by
  have mv : Move Bit (fun z : GMP.Input × Kernel.Answer => ((z.1,z.2.1),z.2.2)) := by
    certify_cost
  exact Checked.output (.frame p.dispatch_checked) mv

def table (p : Programs) (q : Snapshotter) : Code Entry GMP.Outer.Packet :=
  ⟨fun z => Cost.bind (begin q z) fun u => Cost.bind (preserve u) (enter p),
    .pipe (begin_checked q) (.pipe preserve_checked (enter_checked p))⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable (q : Snapshotter) (p : Programs) {r : Params}

def argument (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (a : Frozen.Archive)
    (r : Params) : Request := (GMP.encode G,(r,epsilon r),GMP.mask s,a)

theorem begin_spec (length : r.1 = Driver.dist k)
    (got : (q.run (k,board G s)).1 = (board G s,a)) :
    begin q (r,board G s) =
      (((r,epsilon r),board G s,a),(q.run (k,board G s)).2+4) := by
  have half : r.1 / 2 = k := by rw [length,Driver.dist]; omega
  simp only [begin,Cost.bind,Cost.div,Cost.le,frame,half,got,epsilon,
    Prod.mk.injEq,true_and]
  omega

theorem preserve_spec (r : Params) :
    let z := preserve ((r,epsilon r),board G s,a)
    z.1 = (GMP.encode G,argument G s a r) ∧ z.2 ≤ 5+32*m := by
  obtain ⟨val,cost⟩ := Kernel.duplicate_spec 0 (GMP.encode G).2
  rw [GMP.Reduction.ArrayCode.encode_size] at cost
  simp only [preserve,board,argument,val,true_and]
  omega

theorem table_spec (length : r.1 = Driver.dist k)
    (got : (q.run (k,board G s)).1 = (board G s,a)) :
    let y := (p.select r).run (argument G s a r)
    let z := (table p q).run (r,board G s)
    z.1 = ((GMP.encode G,y.1.1),y.1.2) ∧
      z.2 ≤ (q.run (k,board G s)).2 + y.2 + 18+32*m := by
  obtain ⟨made,cost⟩ := preserve_spec (G := G) (s := s) (a := a) r
  obtain ⟨result,fee⟩ := p.dispatch_spec (argument G s a r)
  change ((p.dispatch (argument G s a r)).1 = ((p.select r).run (argument G s a r)).1)
    at result
  change (p.dispatch (argument G s a r)).2 ≤ ((p.select r).run (argument G s a r)).2+7 at fee
  simp only [table,Cost.bind,begin_spec q length got,made,enter,result,true_and]
  omega

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

def policy (n k : ℕ) := Capped.params n (Driver.dist k)

theorem policy_length (n k : ℕ) : (policy n k).1 = Driver.dist k := rfl
theorem policy_cap (n k : ℕ) : (policy n k).2.1 = Capped.cap n k := rfl

theorem lane (n ℓ : ℕ) :
    (Capped.params n ℓ).2.2 =
      (if ℓ^8 ≤ n then (0,false) else if ℓ^13 ≤ n^3 then (1,false) else
        if ℓ^2000 ≤ n^999 then (2,false) else (3,Policy.packed n ℓ)) := rfl

theorem eps_short {ℓ : ℕ} (hi : (ℓ:ℝ) ≤ Time.scale n (1/8)) :
    epsilon (Capped.params n ℓ) = false := by
  rw [epsilon,lane,ite_eq_left (Policy.first_test.mpr hi)]
  rfl

theorem eps_pair {ℓ : ℕ} (lo : Time.scale n (1/8) < (ℓ:ℝ))
    (hi : (ℓ:ℝ) ≤ Time.scale n (3/13)) :
    epsilon (Capped.params n ℓ) = false := by
  rw [epsilon,lane,ite_eq_right (mt Policy.first_test.mp lo.not_ge),
    ite_eq_left (Policy.second_test.mpr hi)]
  rfl

theorem eps_late {ℓ : ℕ} (hn : 0 < n) (lo : Time.scale n (3/13) < (ℓ:ℝ)) :
    epsilon (Capped.params n ℓ) = true := by
  have early : Time.scale n (1/8) < (ℓ:ℝ) :=
    (Time.scale_mono hn (by norm_num)).trans_lt lo
  rw [epsilon,lane,ite_eq_right (mt Policy.first_test.mp early.not_ge),
    ite_eq_right (mt Policy.second_test.mp lo.not_ge)]
  split <;> rfl

private theorem choose_false {b : Bool} (h : b = false) (ℓ : ℕ) :
    (if b then 1 else ℓ) = ℓ := by cases h; rfl

private theorem choose_true {b : Bool} (h : b = true) (ℓ : ℕ) :
    (if b then 1 else ℓ) = 1 := by cases h; rfl

theorem correct_flag (hn : 0 < n) (ℓ : ℕ) :
    (if epsilon (Capped.params n ℓ) then 1 else ℓ) = Policy.factor n ℓ := by
  by_cases h₁ : (ℓ:ℝ) ≤ Time.scale n (1/8)
  · exact (choose_false (eps_short h₁) ℓ).trans (Capped.h1 hn h₁).1.symm
  by_cases h₂ : (ℓ:ℝ) ≤ Time.scale n (3/13)
  · exact (choose_false (eps_pair (lt_of_not_ge h₁) h₂) ℓ).trans
      (show Policy.factor n ℓ = ℓ from ite_eq_left (Policy.second_test.mpr h₂)).symm
  exact (choose_true (eps_late hn (lt_of_not_ge h₂)) ℓ).trans
    (show Policy.factor n ℓ = 1 from ite_eq_right (mt Policy.second_test.mp h₂)).symm

theorem adjust {ℓ b : ℕ} {o : Outcome m} (hn : 0 < n)
    (law : TableLaw G.matrix (if epsilon (Capped.params n ℓ) then 1 else ℓ) b k s o) :
    TableLaw G.matrix (Policy.factor n ℓ) b k s o :=
  (correct_flag hn ℓ) ▸ law

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

/-- A pointwise claim about a single specialization of the sweep. -/
def Works (p : Body) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (a : Frozen.Archive) (k c : ℕ) (K : ℝ) : Prop :=
  let r := policy n k
  let y := p.run (argument G s a r)
  ∃ o : Outcome m,
    TableLaw G.matrix (Policy.K n k) (Capped.cap n k) k s o ∧
      y.1 = (GMP.mask o.chosen,o.entry.full) ∧
      (y.2:ℝ) ≤ K*Outer.rate n m c (Driver.dist k)

def Ready (p : Programs) (G : Instance (Fin n) (Fin m)) (c : ℕ) (K : ℝ) : Prop :=
  ∀ {s : UMP.Selection m} {k : ℕ} {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    ∀ h : FrozenChart G s t k a, Change.Lineage G.matrix s t h.code →
      Routes.Named a.paths t → Works (p.select (policy n k)) G s a k c K

def Passed (p : Programs) (q : Snapshotter) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (k c : ℕ) (K : ℝ) : Prop :=
  let z := (table p q).run (policy n k,board G s)
  ∃ o : Outcome m, TableLaw G.matrix (Policy.K n k) (Capped.cap n k) k s o ∧
    z.1 = (board G o.chosen,o.entry.full) ∧
    (z.2:ℝ) ≤ K*Outer.rate n m c (Driver.dist k)

/-- Recover a fully annotated chart while retaining the very code map
whose lineage was certified by the physical implementation. -/
theorem retain (snap : Frozen.Snapshot G s t k a)
    (done : (Reverse.execute G.matrix s (2*m+n) k).1 = .done t) :
    ∃ h : FrozenChart G s t k a, h.toSnapshot = snap := by
  obtain ⟨h⟩ := FrozenChart.assemble snap done
  exact ⟨⟨snap,done,h.past,h.facts,h.stamps,h.feasible⟩,rfl⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

theorem price_search (c m : ℕ) :
    Time.search n m k ≤ Outer.rate n m c (Driver.dist k) := by
  have lim : (k:ℝ) ≤ Driver.dist k := by
    exact_mod_cast (show k ≤ Driver.dist k by unfold Driver.dist; omega)
  exact (add_le_add_right
    (mul_le_mul_of_nonneg_right (add_le_add_right lim 1) (Time.scale_nonneg n (1/4)))
    ((m:ℝ)*Time.W n)).trans (Outer.search_rate _ _ _ _)

theorem combine {x y z : ℕ} (shape : Budget.Shape n m k) (nn : 0 ≤ C)
    (extra : z ≤ x+y+18+32*m) (first : (x:ℝ) ≤ C*Time.search n m k)
    (rest : (y:ℝ) ≤ K*Outer.rate n m c (Driver.dist k)) :
    (z:ℝ) ≤ (C+K+50)*Outer.rate n m c (Driver.dist k) := by
  have paid := first.trans (mul_le_mul_of_nonneg_left (price_search c m) nn)
  have cheap : (m:ℝ) ≤ Outer.rate n m c (Driver.dist k) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Time.W_one shape.vertices)).trans
      (Budget.width_rate _ _ _ _)
  have one := Outer.one_rate shape.vertices shape.pairs c (Driver.dist k)
  apply (Nat.cast_le.mpr extra).trans
  push_cast
  linarith only [paid,rest,cheap,one]

theorem supplied {p : Programs} {q : Snapshotter} (nn : 0 ≤ C)
    (shape : Budget.Shape n m k)
    (got : (q.run (k,board G s)).1 = (board G s,a))
    (fee : ((q.run (k,board G s)).2:ℝ) ≤ C*Time.search n m k)
    (body : Works (p.select (policy n k)) G s a k c K) :
    Passed p q G s k c (C+K+50) := by
  obtain ⟨o,law,output,price⟩ := body
  obtain ⟨result,cost⟩ := table_spec q p (policy_length n k) got
  rw [output] at result
  exact ⟨o,law,result,combine shape nn cost fee price⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

inductive Mode
  | short
  | pair
  | third
  | plain
  | packed

def Mode.Range (v : Mode) (n ℓ : ℕ) : Prop :=
  match v with
  | .short => (ℓ:ℝ) ≤ Time.scale n (1/8)
  | .pair => Time.scale n (1/8) < (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ Time.scale n (3/13)
  | .third => Time.scale n (3/13) < (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ Time.scale n Time.cutoff
  | .plain => Time.scale n Time.cutoff < (ℓ:ℝ) ∧ ¬Time.packed n ℓ
  | .packed => Time.scale n Time.cutoff < (ℓ:ℝ) ∧ Time.packed n ℓ

theorem Mode.exhaust (n ℓ : ℕ) : ∃ v : Mode, v.Range n ℓ := by
  by_cases h₁ : (ℓ:ℝ) ≤ Time.scale n (1/8)
  · exact ⟨.short,h₁⟩
  by_cases h₂ : (ℓ:ℝ) ≤ Time.scale n (3/13)
  · exact ⟨.pair,lt_of_not_ge h₁,h₂⟩
  by_cases h₃ : (ℓ:ℝ) ≤ Time.scale n Time.cutoff
  · exact ⟨.third,lt_of_not_ge h₂,h₃⟩
  by_cases h₄ : Time.packed n ℓ
  · exact ⟨.packed,lt_of_not_ge h₃,h₄⟩
  exact ⟨.plain,lt_of_not_ge h₃,h₄⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Time

variable {ℓ : ℕ}

private theorem intermediate {p q : ℝ} (hn : 0 < n) (le : c ≤ d) :
    jUnit n m c ℓ p q ≤ jUnit n m d ℓ p q := by
  have a := scale_nonneg n (1/4096)
  have b := scale_nonneg n (1/64)
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one hn) le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) a)
        (mul_nonneg (mul_nonneg b (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))) _

private theorem critical (hn : 0 < n) (le : c ≤ d) :
    qUnit n m c ℓ ≤ qUnit n m d ℓ := by
  unfold qUnit
  split
  · exact le_rfl
  have w := W_nonneg n
  have v : (1:ℝ) ≤ levels n ℓ := by exact_mod_cast (show 1 ≤ levels n ℓ by unfold levels; omega)
  have left := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v le)
    (mul_nonneg (Nat.cast_nonneg m) w)
  have right := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one hn) le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg (Nat.cast_nonneg (size n ℓ)) 140))
      (scale_nonneg n (4/5)))
  exact add_le_add_right (add_le_add left right) _

theorem rate_mono (hn : 0 < n) (le : c ≤ d) :
    Outer.rate n m c ℓ ≤ Outer.rate n m d ℓ := by
  unfold Outer.rate
  split
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one hn) le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (scale_nonneg _ _))) _
  split
  · exact intermediate hn le
  split
  · exact intermediate hn le
  split
  · exact critical hn le
  exact le_rfl

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

def Programs.atMode (p : Programs) : Mode → Body
  | .short => p.short
  | .pair => p.pair
  | .third => p.third
  | .plain => p.plain
  | .packed => p.packed

variable {ℓ : ℕ}

theorem Programs.selected (p : Programs) (hn : 0 < n) {v : Mode} (r : v.Range n ℓ) :
    p.select (Capped.params n ℓ) = p.atMode v := by
  rw [select,lane]
  have l₁ (h : Time.scale n (3/13) < (ℓ:ℝ)) : ¬ℓ^8 ≤ n :=
    mt Policy.first_test.mp
      (lt_of_le_of_lt (Time.scale_mono hn (by norm_num : (1:ℝ)/8 ≤ 3/13)) h).not_ge
  have l₂ (h : Time.scale n Time.cutoff < (ℓ:ℝ)) : Time.scale n (3/13) < (ℓ:ℝ) :=
    (Time.scale_mono hn (by norm_num [Time.cutoff])).trans_lt h
  cases v with
  | short =>
    rw [ite_eq_left (Policy.first_test.mpr r)]
    rfl
  | pair =>
    rw [ite_eq_right (mt Policy.first_test.mp r.1.not_ge),ite_eq_left (Policy.second_test.mpr r.2)]
    rfl
  | third =>
    rw [ite_eq_right (l₁ r.1),ite_eq_right (mt Policy.second_test.mp r.1.not_ge),
      ite_eq_left (Policy.third_test.mpr r.2)]
    rfl
  | plain =>
    have eq : Policy.packed n ℓ = false := Bool.eq_false_iff.mpr (mt Policy.packed_test.mp r.2)
    rw [ite_eq_right (l₁ (l₂ r.1)),ite_eq_right (mt Policy.second_test.mp (l₂ r.1).not_ge),
      ite_eq_right (mt Policy.third_test.mp r.1.not_ge),eq]
    rfl
  | packed =>
    have eq : Policy.packed n ℓ = true := Policy.packed_test.mpr r.2
    rw [ite_eq_right (l₁ (l₂ r.1)),ite_eq_right (mt Policy.second_test.mp (l₂ r.1).not_ge),
      ite_eq_right (mt Policy.third_test.mp r.1.not_ge),eq]
    rfl

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

def Provides (v : Mode) (p : Body) (c : ℕ) (K : ℝ) : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    v.Range n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
      Change.Lineage G.matrix s t h.code → Routes.Named a.paths t → Works p G s a k c K

def Conditional (v : Mode) := ∃ (p : Body) (c : ℕ) (K : ℝ), 0 ≤ K ∧ Provides v p c K

def Uniform (p : Programs) (c : ℕ) (K : ℝ) :=
  ∀ {n m : ℕ} (G : Instance (Fin n) (Fin m)), Ready p G c K

theorem Provides.expand {v : Mode} {p : Body} (h : Provides v p c K)
    (nn : 0 ≤ K) (le : c ≤ d) (top : K ≤ C) : Provides v p d C := by
  intro n m k G s t a sh pos lo mode chart line named
  obtain ⟨o,law,value,fee⟩ := h sh pos lo mode chart line named
  have one := Outer.one_rate sh.vertices sh.pairs c (Driver.dist k)
  exact ⟨o,law,value,fee.trans (mul_le_mul top (rate_mono sh.vertices le)
    (zero_le_one.trans one) (nn.trans top))⟩

theorem uniform {p : Programs} (all : ∀ v : Mode, Provides v (p.atMode v) c K) :
    Uniform p c K := by
  intro n m G s k t a sh pos lo h line named
  obtain ⟨v,mode⟩ := Mode.exhaust n (Driver.dist k)
  have result := all v sh pos lo mode h line named
  have sel : p.select (policy n k) = p.atMode v := p.selected sh.vertices mode
  rw [sel]
  exact result

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

theorem assemble (sh : Conditional .short) (pa : Conditional .pair) (th : Conditional .third)
    (pl : Conditional .plain) (pk : Conditional .packed) :
    ∃ p c K, 0 ≤ K ∧ Uniform p c K := by
  obtain ⟨p₀,c₀,K₀,z₀,h₀⟩ := sh
  obtain ⟨p₁,c₁,K₁,z₁,h₁⟩ := pa
  obtain ⟨p₂,c₂,K₂,z₂,h₂⟩ := th
  obtain ⟨p₃,c₃,K₃,z₃,h₃⟩ := pl
  obtain ⟨p₄,c₄,K₄,z₄,h₄⟩ := pk
  refine ⟨⟨p₀,p₁,p₂,p₃,p₄⟩,c₀+c₁+c₂+c₃+c₄,K₀+K₁+K₂+K₃+K₄,by positivity,uniform ?_⟩
  intro v
  cases v with
  | short => exact h₀.expand z₀ (by omega) (by linarith)
  | pair => exact h₁.expand z₁ (by omega) (by linarith)
  | third => exact h₂.expand z₂ (by omega) (by linarith)
  | plain => exact h₃.expand z₃ (by omega) (by linarith)
  | packed => exact h₄.expand z₄ (by omega) (by linarith)

end GMP.Panels.Shelf
