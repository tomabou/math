import NR53.RatioChoice
import NR53.PaidSplit
import NR53.OblongBill
import NR53.RatioPrice

/-! Execute the dimension test and then exactly one of two implementations of the same function. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

section
variable {X Y : Type} {x : I → X} {y : I → Y} {n t : I → ℕ}

theorem available (u : 9/4 < s) : Aspect 2 3 (slope s) := by
  rw [slope,ite_eq_left u,show s-1/12=13/6+(s-9/4) by ring]
  exact aspect (by linarith)

theorem decide_plain (h : 2 ≤ s) (p : ∀ i, 0 < n i) (q : ∀ i, n i ≤ t i) :
    Paid F (fun i => (n i,t i)) (fun i => decide (plain (n i) (t i)))
      (fun i => tariff s (n i) (t i)) := by
  let T := fun i => tariff s (n i) (t i)
  have b := enough_time p q h
  have a := Paid.input (F:=F) (a:=fun i => (n i,t i)) (T:=T)
  have v := paid_span F n t b (fun i =>
    (box (p i) ((p i).trans_le (q i)) h le_rfl le_rfl).1)
  have f := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have d := Interval.fixed_power (F:=F) 12
  exact (a.pair v).thenFixed
    ((f.fst.fst.times (f.fst.snd.seq d)).atMost (f.snd.seq d)) b

theorem select (h : 2 ≤ s) (p : ∀ i, 0 < n i) (q : ∀ i, n i ≤ t i)
    (d : Paid F x (fun i => (n i,t i)) (fun i => tariff s (n i) (t i)))
    (a : Paid F x y (fun i => wideTime s (n i) (t i)))
    (b : Aspect 2 3 (slope s) → Paid F x y (fun i => price (slope s) (n i) (t i))) :
    Paid F x y (fun i => tariff s (n i) (t i)) := by
  by_cases e : 9/4 < s
  · apply Paid.test (p:=fun i => plain (n i) (t i)) (enough_time p q h)
      (d.seq (decide_plain h p q))
    · exact (a.pull Subtype.val).mono (fun i => (shorter (p i.val) i.property).symm.le)
    · exact ((b (available e)).pull Subtype.val).mono
        (fun i => (longer (p i.val) e i.property).symm.le)
  exact a.mono (fun _ => (plain_only e _ _).symm.le)

end

/-! Exact invariance under extending an all-zero suffix, including all the default entries outside the visible block. -/
section

def Clean (t : ℕ) (X : Grid F) := ∀ i j, t ≤ j → X i j = 0

variable {X Y : Grid F} {A B : Table F}

theorem rect_clean (n : ℕ) (X : Grid F) : Clean t (rectangle n t X) := by
  intro i j h
  by_cases a : i < n <;> simp [rectangle,tab,a,not_lt.mpr h]

theorem Clean.rect (a : Clean t X) (h : t ≤ w) :
    rectangle n w X = rectangle n t X := by
  funext i j
  by_cases l : i < n
  · by_cases d : j < t
    · rw [rectangle_in _ l d,rectangle_in _ l (d.trans_le h)]
    have b := a i j (not_lt.mp d)
    simp [rectangle,tab,l,d,b]
  simp [rectangle,tab,l]

theorem Clean.block (a : Clean t X) (h : t ≤ w) :
    lower n w X = lower n t X := by
  unfold lower
  exact Clean.rect (X:=fun i j => X (n+i) j) (fun i j => a (n+i) j) h

theorem Clean.update (a : Clean t X) (b : Clean t B.2) (h : t ≤ w) :
    reduce n k w X B = reduce n k t X B := by
  unfold reduce
  apply Clean.rect _ h
  intro i j d
  simp [dot,a i j d,fun r => b r j d]

theorem Clean.merge (a : Clean t A.2) (b : Clean t B.2) (h : t ≤ w) :
    stack n w A B = stack n t A B := by
  unfold stack
  congr 1
  apply Clean.rect _ h
  intro i j d
  simp [a i j d,b _ j d]

end

/-! Ordinary Gaussian elimination and the priced variant with constant prices choose exactly the same pivot, even on a zero row. -/
def flat : Mem ℤ := fun _ => 0

theorem find_flat (a : Mem F) (w : ℕ) : Priced.find flat w a = Elim.find w a := by
  let f := fun j k : ℕ => if a j = 0 then k else j
  let p := Priced.test a
  have step (k j : ℕ) : NR53.prefer p flat j k = f j k := by
    unfold NR53.prefer flat f p Priced.test
    simp
  have aux (k : ℕ) :
      (if p (largest p flat (k+1)) then largest p flat (k+1) else w) = scan w f (k+1) := by
    induction k with
    | zero =>
      rw [largest,scan,scan,step,scan,scan]
      simp [p,Priced.test,f]
    | succ k ih =>
      change (if p (NR53.prefer p flat (k+1) (largest p flat (k+1))) then
        NR53.prefer p flat (k+1) (largest p flat (k+1)) else w) = f (k+1) (scan w f (k+1))
      rw [step]
      by_cases u : a (k+1) = 0
      · simpa only [f,u,ite_true] using ih
      simp [p,Priced.test,u,f]
  cases w with
  | zero =>
    change (if Priced.test a 0 then (0:ℕ) else 0) = 0
    exact ite_self _
  | succ j => exact aux j

theorem solve_flat (w t d : ℕ) (X : Grid F) :
    Priced.solve flat w t d X = Elim.solve w t d X := by
  induction d generalizing X with
  | zero => simp only [Priced.solve,Elim.solve,Priced.oneRow,Elim.oneRow,find_flat]
  | succ d ih => simp only [Priced.solve,Elim.solve,ih]

/-! Both recursive branches preserve trailing zeros. Extending the width does not alter any pivot, including the inactive sentinel. -/
section
variable {X : Grid F} {A B : Table F}

theorem result_clean (k t d : ℕ) (X : Grid F) : Clean t (Elim.solve k t d X).2 := by
  cases d with
  | zero => exact rect_clean _ _
  | succ d => rw [Elim.solve];exact rect_clean _ _

theorem solve_more (h : t ≤ w) (k d : ℕ) (a : Clean t X) :
    Elim.solve k w d X = Elim.solve k t d X := by
  induction d generalizing X with
  | zero =>
    rw [Elim.solve,Elim.solve,Elim.oneRow,Elim.oneRow]
    congr 1
    apply Clean.rect _ h
    intro i j p
    simp [a 0 j p]
  | succ d ih =>
    let u := 2^d
    let A := Elim.solve k t d X
    let Y := lower u t X
    let B := Elim.solve k t d (reduce u k t Y A)
    have b : Clean t A.2 := result_clean _ _ _ _ 
    have c : Clean t B.2 := result_clean _ _ _ _
    have f : Clean t Y := rect_clean _ _
    have g : Clean t (reduce u k t Y A) := rect_clean _ _
    have l : Clean t (reduce u k t A.2 B) := rect_clean _ _
    rw [Elim.solve,Elim.solve]
    rw [ih a,a.block h,f.update b h,ih g]
    unfold unite
    rw [b.update c h]
    exact Clean.merge (A:=(A.1,reduce u k t A.2 B)) (B:=B) l c h

theorem eliminate_more (n k t : ℕ) (X : Grid F) :
    Priced.eliminate flat n k (span n t) (rectangle n t X) = eliminate n k t X := by
  have a : Clean t (rectangle n t X) := rect_clean _ _
  have z : rectangle n t (rectangle n t X) = rectangle n t X :=
    rectangle_congr (fun _ _ h l => rectangle_in _ h l)
  have g : Clean (t+n) (rectangle n t X) :=
    fun i j l => a i j (le_trans (Nat.le_add_right ..) l)
  rw [Priced.eliminate,eliminate,solve_flat,a.rect (old n t),z]
  exact solve_more (Nat.add_le_add_right (old n t) _) _ _ g

end

/-! Pad the short inner dimension with zero entries in the left factor. Cropping the output restores the exact default values at every other address. -/
section

def extend (x : Job F) : Job F :=
  ((x.1.1,x.1.1),rectangle x.1.1 x.1.2 x.2.1,x.2.2)

omit [DecidableEq F] in
theorem crop (x : Job F) (h : x.1.2 ≤ x.1.1) (t : ℕ) :
    rectangle x.1.1 t (NR53.wide (extend x) (span x.1.1 t)) = NR53.wide x t := by
  apply rectangle_congr
  intro i j hi hj
  unfold NR53.wide extend
  dsimp only
  rw [rectangle_in _ hi (hj.trans_le (old x.1.1 t))]
  unfold dot
  rw [Fin.sum_univ_eq_sum_range (fun k => rectangle x.1.1 x.1.2 x.2.1 i k*x.2.2 k j),
    Fin.sum_univ_eq_sum_range (fun k => x.2.1 i k*x.2.2 k j)]
  symm
  apply sum_subset_zero_on_sdiff (range_mono h)
  · intro k hk
    have d : ¬ k < x.1.2 := fun u => (mem_sdiff.mp hk).2 (mem_range.mpr u)
    simp [rectangle,tab,hi,d]
  · intro k hk
    rw [rectangle_in _ hi (mem_range.mp hk)]

end

/-! Multiply n by k and k by t for arbitrary t and k at most n. This includes the explicit outer copy, the padded product and the cropped result. -/
theorem product (p : Aspect 2 3 s) (x : I → Job F) (t : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (hk : ∀ i, (x i).1.2 ≤ (x i).1.1) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => price s (x i).1.1 (t i)) := by
  let a := fun i => (x i,t i)
  let T := fun i => price s (x i).1.1 (t i)
  let n := fun i => (x i).1.1
  let m := fun i => span (n i) (t i)
  have b := budget p.gt.le hn t
  have src := Paid.input (F:=F) (a:=a) (T:=T)
  have dims := src.fst.fst
  let z := Fixed.var (F:=F) (X:=Job F × ℕ)
  let g := Fixed.var (F:=F) (X:=((Job F × ℕ) × ℕ) × ℕ)
  have y := z.fst.fst.fst.payRect z.fst.fst.snd
    ((g.fst.fst.fst.snd.fst.get g.fst.snd).get g.snd) a b
      (fun i => area p.gt.le (hn i) le_rfl ((hk i).trans (enough _ _)))
  have u := (dims.fst.pair src.snd).seq (paid_span F n t b
    (fun i => (wide_box (hn i) (enough _ _) p.gt.le).1))
  have e : Paid F a (fun i => (extend (x i),m i)) T :=
    ((dims.fst.pair dims.fst).pair (y.pair src.fst.snd.snd)).pair u
  have h : ∀ i, fits 2 3 (n i) (m i) :=
    fun i => (cube _ _).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  have f := e.seq (p.product (fun i => extend (x i)) m hn (fun _ => enough ..)
    (fun _ => rfl) h)
  let c := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Grid F)
  let v := Fixed.var (F:=F) (X:=(((ℕ × ℕ) × Grid F) × ℕ) × ℕ)
  exact (((dims.fst.pair src.snd).pair f).seq
    (c.fst.fst.payRect c.fst.snd ((v.fst.fst.snd.get v.fst.snd).get v.snd) _ b
      (fun i => area p.gt.le (hn i) le_rfl (old _ _)))).congr
    (fun i => crop _ (hk i) _)

/-! An arbitrary-width elimination with the very same inactive indices and pivot table as the unpadded recursion. -/
theorem elimination (p : Aspect 2 3 s)
    (n w t : I → ℕ) (X : I → Grid F) (hn : ∀ i, 0 < n i) (hw : ∀ i, w i ≤ t i) :
    Paid F (fun i => ((n i,w i,t i),X i))
      (fun i => eliminate (n i) (w i) (t i) (X i))
      (fun i => price s (n i) (t i)) := by
  let a := fun i => ((n i,w i,t i),X i)
  let T := fun i => price s (n i) (t i)
  let y := fun i => span (n i) (t i)
  let Z := fun i => rectangle (n i) (t i) (X i)
  have b := budget p.gt.le hn t
  have src := Paid.input (F:=F) (a:=a) (T:=T)
  have u := (src.fst.fst.pair src.fst.snd.snd).seq
    (paid_span F n t b (fun i => (wide_box (hn i) (enough _ _) p.gt.le).1))
  have v := Fixed.var (F:=F) (X:=Args F)
  have j := Fixed.var (F:=F) (X:=(Args F × ℕ) × ℕ)
  have y₁ : Paid F a Z T := v.fst.fst.payRect v.fst.snd.snd
    ((j.fst.fst.snd.get j.fst.snd).get j.snd) a b
      (fun i => area p.gt.le (hn i) le_rfl (old _ _))
  have pre : Paid F a (fun i => (((n i,w i,y i),Z i),flat)) T :=
    ((src.fst.fst.pair (src.fst.snd.fst.pair u)).pair y₁).pair
      ((Fixed.int 0).empty.paid _ b)
  exact (pre.seq (Oblong.paid_eliminate p p.gt n w y Z (fun _ => flat) hn
    (fun i => (hw i).trans (old ..)) (fun _ => enough ..)
    (fun _ => cube ..))).congr (fun i => eliminate_more ..)

/-! Uniform selection of multiplication and elimination code for unbounded dimensions. The test is made before inspecting any matrix entries. -/
theorem multiply (P : ProductSpec F s (fun n b => b ≤ n)) (h : 2 ≤ s)
    (x : I → Job F) (t : I → ℕ) (p : ∀ i, 0 < (x i).1.1)
    (q : ∀ i, (x i).1.1 ≤ t i) (k : ∀ i, (x i).1.2 ≤ (x i).1.1) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => tariff s (x i).1.1 (t i)) :=
  select h p q (Paid.input.fst.fst.fst.pair Paid.input.snd)
    (P.wide h x t p q k k) (fun f => product f x t p k)

theorem eliminate_at (P : ProductSpec F s (fun n b => b ≤ n)) (h : 2 < s)
    (n w t : I → ℕ) (X : I → Grid F) (p : ∀ i, 0 < n i) (u : ∀ i, w i ≤ t i)
    (q : ∀ i, n i ≤ t i) :
    Paid F (fun i => ((n i,w i,t i),X i))
      (fun i => eliminate (n i) (w i) (t i) (X i))
      (fun i => tariff s (n i) (t i)) :=
  select h.le p q (Paid.input.fst.fst.pair Paid.input.fst.snd.snd)
    (Elim.paid_eliminate P h n w t X p u q) (fun f => elimination f n w t X p u)

end NR53.WideChoice
