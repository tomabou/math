import NR53.AdaptiveChange

/-! Batch an entire run into one adaptive directive. The extra price in each cell is the elapsed duration before that axis arrives. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
namespace Delayed
open Adaptive
variable [DecidableEq F] {s : ℝ}

abbrev Item := Action × Mem ℤ
abbrev Line := ℕ × ℕ × Mem Item × Grid ℤ
abbrev Task (F : Type) := Line × Guides × Grid F

def shifted (n : ℕ) (u : Guides) (x : Item) : Guides :=
  (tab 0 n (fun i => u.1 i + x.2 i),u.2)

def writeBack (n : ℕ) (u : Guides) (x : Item) (y : Guides) : Guides :=
  (tab 0 n (fun i => if x.1.1 i then y.1 i else u.1 i),y.2)

def next (n : ℕ) (u : Guides) (x : Item) (a : ℕ) :=
  writeBack n u x (amend n (shifted n u x) x.1 a)

def direct (n : ℕ) (u : Guides) (x : Item) :=
  make (shifted n u x) x.1

def step (q : Line) (u : Guides) (i : ℕ) (z : Mem F) :=
  let c := ballot (q.2.1,fun _ => direct q.2.1 u (q.2.2.1 i)) q.2.2.2 i z
  (c,if i < q.1 then next q.2.1 u (q.2.2.1 i) c.1 else u)

def data (x : Task F) := rectangle x.1.1 x.1.2.1 x.2.2

def guides (x : Task F) := before (step x.1) (data x) x.2.1

def plan (x : Task F) (i : ℕ) := direct x.1.2.1 (guides x i) (x.1.2.2.1 i)

def solve (x : Task F) :=
  Adaptive.run (step x.1) (2*x.1.2.1) (Nat.clog 2 x.1.1) 0 x.2.1 (data x)

def Success (x : Task F) (r : Answer F Guides) :=
  Answers false (ballot (x.1.2.1,plan x) x.1.2.2.2) (data x) x.1.1 r.1 ∧
  r.2 = guides x x.1.1

theorem frozen_eq (x : Task F) :
    frozen (step x.1) (data x) x.2.1 = ballot (x.1.2.1,plan x) x.1.2.2.2 := by
  rfl

theorem changed (x : Task F) (i : ℕ) :
    guides x (i+1) =
      if i < x.1.1 then next x.1.2.1 (guides x i) (x.1.2.2.1 i)
        (action false (ballot (x.1.2.1,plan x) x.1.2.2.2) (data x) i).1
      else guides x i := by
  rw [← frozen_eq,action,prefix_eq]
  rfl

theorem after (x : Task F) (h : x.1.1 ≤ n) : guides x n = guides x x.1.1 := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ i h ih => rw [changed,ite_eq_right (by omega),ih]

theorem success (x : Task F) : Success x (solve x) := by
  have p (i) : Pad (2*x.1.2.1) (data x i) := by
    intro j h
    have l : x.1.2.1 ≤ j := by omega
    by_cases e : i < x.1.1 <;> simp [data,rectangle,tab,e,Nat.not_lt.mpr l]
  have e (u : Guides) (i : ℕ) (z : Mem F) : Pad (2*x.1.2.1) (step x.1 u i z).1.2 := by
    intro j h
    exact pad_ballot (x.1.2.1,fun _ => direct x.1.2.1 u (x.1.2.2.1 i)) x.1.2.2.2 i z j (by dsimp;omega)
  have l : x.1.1 ≤ 2^Nat.clog 2 x.1.1 := Nat.le_pow_clog (by decide) _
  obtain ⟨w,z⟩ := reported (d:=Nat.clog 2 x.1.1) e p x.2.1
  rw [frozen_eq] at w
  exact ⟨fun i h => w i (h.trans_le l),z.trans (after x l)⟩

/-! Charge the scans which add the delays on input and restore the unrelated coordinates on output. -/
abbrev Frame (F : Type) := Line × Guides × ℕ × Mem F

def table (F : Type) [Field F] [DecidableEq F] (q : I → Line) :
    Adaptive.Table F Guides Line I := ⟨q,fun i => (q i).2.1,fun i => step (q i)⟩

theorem paid_shifted (x : I → Frame F) (p : ∀ i, 0 < (x i).1.2.1) :
    Paid F x (fun i => shifted (x i).1.2.1 (x i).2.1 ((x i).1.2.2.1 (x i).2.2.1))
      (fun i => ((x i).1.2.1:ℝ)) := by
  have h : Budget (fun i => ((x i).1.2.1:ℝ)) := Budget.of_nat p
  have v := Fixed.var (F:=F) (X:=Frame F)
  have w := Fixed.var (F:=F) (X:=Frame F × ℕ)
  have y := (w.fst.snd.fst.fst.get w.snd).plus
    ((w.fst.fst.snd.snd.fst.get w.fst.snd.snd.fst).snd.get w.snd)
  exact (v.fst.snd.fst.payTab (.int 0) y x h (fun _ => le_rfl)).pair
    (v.snd.fst.snd.paid x h)

theorem paid_back (x : I → Frame F × Guides) (p : ∀ i, 0 < (x i).1.1.2.1) :
    Paid F x (fun i => writeBack (x i).1.1.2.1 (x i).1.2.1
      ((x i).1.1.2.2.1 (x i).1.2.2.1) (x i).2) (fun i => ((x i).1.1.2.1:ℝ)) := by
  have h : Budget (fun i => ((x i).1.1.2.1:ℝ)) := Budget.of_nat p
  have v := Fixed.var (F:=F) (X:=Frame F × Guides)
  have w := Fixed.var (F:=F) (X:=(Frame F × Guides) × ℕ)
  have u := w.fst.fst
  have bit := (u.fst.snd.snd.fst.get u.snd.snd.fst).fst.fst.get w.snd
  have row := bit.branch (w.fst.snd.fst.get w.snd) (u.snd.fst.fst.get w.snd)
  exact (v.fst.fst.snd.fst.payTab (.int 0) row x h (fun _ => le_rfl)).pair
    (v.snd.snd.paid x h)

/-! Pay for all primitive scans in each adaptive block of the compressed rule. -/
theorem paid_choice (x : I → Frame F) (p : ∀ i, 0 < (x i).1.2.1) :
    Paid F x (fun i => (step (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).1)
      (fun i => ((x i).1.2.1:ℝ)) := by
  let q : I → Settings := fun i =>
    ((x i).1.2.1,fun _ => direct (x i).1.2.1 (x i).2.1 ((x i).1.2.2.1 (x i).2.2.1))
  have h : Budget (fun j => ((x j).1.2.1:ℝ)) := Budget.of_nat p
  have y := paid_shifted x p
  have z := Fixed.var (F:=F) (X:=Frame F × Guides)
  have v := z.fst
  have w := z.snd
  have k := (v.fst.snd.snd.fst.get v.snd.snd.fst).fst
  have b := (Fixed.num 0).pair (w.fst.pair (k.snd.fst.pair (k.snd.snd.pair w.snd)))
  have a : Paid F x (fun i => ((q i,(x i).1.2.2.2),(x i).2.2)) (fun i => ((x i).1.2.1:ℝ)) :=
    (Paid.input.pair y).thenFixed (((v.fst.snd.fst.pair b.empty).pair v.fst.snd.snd.snd).pair v.snd.snd) h
  exact a.seq (paid_ballot _ p)

set_option maxHeartbeats 900000 in
theorem paid_step (q : I → Line) (p : ∀ i, 0 < (q i).2.1) :
    (table F q).Calls := by
  let J := I × Guides × ℕ × Mem F
  let x := fun i : J => (q i.1,i.2)
  let T := fun i : J => ((q i.1).2.1:ℝ)
  have h : Budget T := Budget.of_nat (fun i => p i.1)
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have u := paid_choice x (fun i => p i.1)
  have v := Fixed.var (F:=F) (X:=Frame F)
  have g := (v.fst.snd.snd.fst.get v.snd.snd.fst).paid x h
  have y := paid_shifted x (fun i => p i.1)
  have m := (a.fst.snd.fst.pair (y.pair (g.fst.pair u.fst))).seq
    (paid_amend _ (fun i => p i.1))
  have c := (a.pair m).seq (paid_back _ (fun i => p i.1))
  have z := Fixed.var (F:=F) (X:=Frame F × Guides)
  exact u.pair ((a.pair c).thenFixed
    ((z.fst.snd.snd.fst.lt z.fst.fst.fst).by_test z.snd z.fst.snd.fst) h)

/-! Recover intermediate entries without storing all the original vectors. A single scalar scan per axis logs the offset and the retained value in each run. -/
section

abbrev Entry (F : Type) := ℤ × F
abbrev Track (F : Type) := ℤ × Mem (Entry F)
abbrev Log (F : Type) := Mem (Change F) × Grid (Entry F)
abbrev Page (F : Type) := Task F × Mem (Change F)

def deltaPrice (x : Item) (a i : ℕ) (p : ℤ) :=
  if x.1.1 i then
    if i = a then (p + x.2 i) + x.1.2.2 else (p + x.2 i) - x.1.2.2
  else p

def tick (x : Item) (v : Change F) (i k : ℕ) (u : Track F) : Track F :=
  (deltaPrice x v.1 i u.1,store u.2 k (u.1 + x.2 i - x.1.2.1,unit F v.1 i - v.2 i))

def track (q : Page F) (i : ℕ) :=
  scan ((q.1.2.1.1 i,fun _ => (0,0)) : Track F) (fun k => tick (q.1.1.2.2.1 k) (q.2 k) i k)

def logBook (q : Page F) : Log F :=
  (q.2,tab (fun _ => (0,0)) q.1.1.2.1 fun i => (track q i q.1.1.1).2)

def written (x : Task F) := logBook (x,(solve x).1.1)

def query (v : Log F) (k i : ℕ) (t t' : ℤ) : F :=
  if i = (v.1 k).1 then 1 else
  if t ≤ (v.2 i k).1 ∧ (v.2 i k).1 < t' then (v.2 i k).2 else 0

variable {k : ℕ}

theorem tracking {x : Task F} (w : i < x.1.2.1) (e : k ≤ x.1.1) :
    (track (x,(solve x).1.1) i k).1 = (guides x k).1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ((success x).1 k e).1
    change deltaPrice (x.1.2.2.1 k) ((solve x).1.1 k).1 i
      (track (x,(solve x).1.1) i k).1 = _
    rw [ih (by omega),h,changed,ite_eq_left (show k < x.1.1 from e)]
    simp only [deltaPrice,next,writeBack,amend,shifted,tab_in _ _ w]
    split <;> rfl

theorem logged {x : Task F} (w : i < x.1.2.1) (h : k < x.1.1) :
    (written x).2 i k =
      ((plan x k).2.1 i - (plan x k).2.2.1,
      unit F ((solve x).1.1 k).1 i - ((solve x).1.1 k).2 i) := by
  have r (n : ℕ) (e : k < n) :
      (track (x,(solve x).1.1) i n).2 k =
        (track (x,(solve x).1.1) i (k+1)).2 k := by
    induction n,e using Nat.le_induction with
    | base => rfl
    | succ n d ih =>
      simp only [track,scan,tick,store_other _ _ (by omega : k ≠ n)]
      exact ih
  simp only [written,logBook,tab_in _ _ w,r _ h]
  have f := tracking (x:=x) w h.le
  simp only [track,scan,tick,store,ite_true,plan,direct,make,shifted,tab_in _ _ w]
  rw [← f]
  rfl

end

end Delayed

end NR53.Replace
