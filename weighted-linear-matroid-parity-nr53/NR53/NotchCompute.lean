import NR53.NotchData
import NR53.LadPass

/-! Fixed scalar cost for each of the field and lag entries of the compressed job. The min and max are comparisons of indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}

section
variable {w : Plan} {a b : Cursor} {i u : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
namespace Elementary
variable (h : Elementary f)

include h

theorem field : Fixed F (fun v : (Datum F H × ℕ) × ℕ => f.field v.1.1 v.1.2 v.2) := by
  have a := Fixed.var (F:=F) (X:=(Datum F H × ℕ) × ℕ)
  have d := a.fst.fst.snd.snd
  have p := d.get a.fst.snd
  have q := d.get (a.fst.snd.inc (.num 1))
  have s := a.fst.fst.fst.fst.snd.pair p.fst
  have r := s.pair a.snd
  exact Fixed.by_test (a.snd.eq (s.seq h.pin)) (.lit 1)
    (((r.pair q.snd).seq h.sum).sub ((r.pair p.snd).seq h.sum))

theorem waitAt : Fixed F (fun v : (Datum F H × ℕ) × ℕ => f.waitAt v.1.1 v.1.2 v.2) := by
  have a := Fixed.var (F:=F) (X:=(Datum F H × ℕ) × ℕ)
  have d := a.fst.fst.snd.snd
  have p := d.get a.fst.snd
  have q := d.get (a.fst.snd.inc (.num 1))
  have s := a.fst.fst.fst.fst.snd.pair p.fst
  have u := (a.fst.fst.fst.fst.fst.snd.snd.get p.fst).snd.get a.snd
  have t := Ladder.fixed_max p.snd (Ladder.fixed_min q.snd u)
  exact ((s.pair t).seq h.time).minus ((s.pair p.snd).seq h.time)

theorem paid_flag (a : ι → Datum F H × ℕ) (b : Budget T)
    (c : ∀ i, (width (plan (a i).1) : ℝ) ≤ T i) :
    Paid F a (fun i => f.flag (a i).1 (a i).2) T := by
  have r := Fixed.var (F:=F) (X:=Datum F H × ℕ)
  have p := r.fst.snd.snd.get r.snd
  have q := r.fst.snd.snd.get (r.snd.inc (.num 1))
  have s := r.fst.fst.fst.snd.pair p.fst
  have u := (s.pair p.snd).seq h.time
  have z := ((s.pair q.snd).seq h.time).minus u
  have y := Fixed.var (F:=F) (X:=(Datum F H × ℕ) × ℕ)
  have j := ((y.fst.seq r.fst.fst.fst.fst.snd.snd).get (y.fst.seq p.fst)).snd.get y.snd
  have d := r.fst.fst.fst.fst.fst.snd.payTab (.bit false)
    (j.lt (y.fst.seq q.snd)) a b c
  exact ((s.seq h.pin).paid a b).pair ((((r.fst.fst.fst.snd.seq h.bid).get p.snd).paid a b).pair
    ((u.paid a b).pair ((z.paid a b).pair d)))

end Elementary
end

/-! Assemble the two rectangles and the directives from the split table, charging each touched cell. -/
section
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}

namespace Elementary
variable (h : Elementary f)

include h

theorem paid_arg (a : ι → Datum F H) (b : Budget T)
    (bound : ∀ i, (((a i).2.1:ℝ)+1) * ((width (plan (a i)):ℝ)+1) ≤ T i) :
    Paid F a (fun i => f.arg (a i)) T := by
  let U := fun i => (width (plan (a i)):ℝ)+1
  let q := fun i => (a i).2.1
  have r : Budget U := fun i => by simp [U]
  have v := Fixed.var (F:=F) (X:=Datum F H)
  have w := Fixed.var (F:=F) (X:=Datum F H × ℕ)
  have j (i : ι) : (q i:ℝ) * U i ≤ ((1:ℕ):ℝ) * T i := by
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (r.nonneg i)).trans (bound i)
  have m (i : ι) : (q i:ℝ) ≤ T i ∧ (width (plan (a i)):ℝ) ≤ T i ∧
      (q i:ℝ) * width (plan (a i)) ≤ T i := by
    have s : ((q i:ℝ)+1) * ((width (plan (a i)):ℝ)+1) ≤ T i := bound i
    constructor
    · nlinarith
    constructor <;> nlinarith
  have g := v.snd.fst.paid a b
  have n := v.fst.fst.fst.fst.snd
  have d := v.snd.fst.payRect n h.field a b m
  have c : Fixed F (fun _ : Datum F H => ((0,fun _ => 0,0,0,fun _ => false) :
      Replace.Directive)) :=
    (Fixed.num 0).pair ((Fixed.int 0).empty.pair
      ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  have e := h.paid_flag (fun i : Tick q => (a i.1,i.2.val)) (r.pull Sigma.fst)
    (fun _ => le_add_of_nonneg_right zero_le_one)
  have t := (w.fst.seq n).payTab (.int 0) h.waitAt (fun i : Tick q => (a i.1,i.2.val))
    (r.pull Sigma.fst) (fun _ => le_add_of_nonneg_right zero_le_one)
  have l := Paid.tabulate (f:=fun i => f.flag (a i)) b r 1 j g (c.paid a b) e
  have y := Paid.tabulate (f:=fun i k => tab 0 (width (plan (a i))) (f.waitAt (a i) k))
    b r 1 j g ((Fixed.int 0).empty.paid a b) t
  have k := v.fst.snd.fst.pair (v.fst.fst.fst.snd.fst.pair v.fst.snd.snd)
  exact ((g.pair (((n.paid a b).pair l).pair d)).pair (k.paid a b)).pair y

end Elementary

/-! The total preprocessing time is linear in the width times one plus the number of old pages and flipped axes. Even an invalid plan cannot overrun its loop bound. -/
theorem logged_le (w : Plan) (k : ℕ) : (log w k).1 ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change (note w k (log w k)).1 ≤ _
    simp only [note]
    split
    · exact le_rfl
    · omega

theorem paid_assemble (F : Type) [Field F] [DecidableEq F] (a : ι → DataSet F H) :
    Paid F a (fun i => assemble (a i)) (fun i => work (a i).1.1) := by
  have w := Fixed.var (F:=F) (X:=DataSet F H)
  have b : Budget (fun i => work (a i).1.1) := fun i =>
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (work_le _)
  exact Paid.input.pair ((w.fst.fst.paid a b).seq (paid_table F _))

theorem Elementary.paid_preprocess (h : Elementary f) (a : ι → DataSet F H) :
    Paid F a (fun i => (table (a i).1.1,f.arg (assemble (a i)))) (fun i => work (a i).1.1) := by
  have b : Budget (fun i => work (a i).1.1) := fun i =>
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (work_le _)
  have g := paid_assemble F a
  refine g.snd.pair (g.seq (h.paid_arg _ b ?_))
  intro i
  dsimp only [assemble,table,work,plan]
  gcongr
  exact logged_le _ _

/-! The charge is governed by coarse pages and actual flips. The original and split records satisfy the complete input relation for the compressed pivot computation. -/
namespace Source
variable (v : Source f x e s z) (u : Prepared x e r α π p s P₀ A₀ A Z W)

include v u

theorem runs (g : Exact z.1.1 d) :
    Runs x e (f.job (z,d)) (axes v d) (cut d) (len d) (f.lag (z,d)) := by
  refine ⟨?_,fun _ => rfl,g.zero,g.last.trans v.last,fun k b => (g.walk _ b).add,
    fun _ b => v.old u g b,fun _ b => v.area g b,?_,?_,?_,?_,?_⟩
  · change (z.2.1,active z.1.1,z.2.2) = _
    rw [v.base,v.flips]
  · intro k b
    change k < d.1 at b
    rw [flags b]
    exact congrFun v.bid _
  · intro k b
    change k < d.1 at b
    rw [flags b]
    have q := g.walk _ b
    have m := q.upper
    rw [q.add] at m
    exact v.fee _ q.page (cut d k) q.lower (by omega)
  · intro k b
    change k < d.1 at b
    rw [flags b]
    change f.time (key (z,d) k,cut d (k+1)) - f.time (key (z,d) k,cut d k) = _
    rw [(g.walk k b).add]
    exact v.elapsed u (g.walk _ b) le_rfl
  · intro k b i
    change k < d.1 at b
    have l := (e i).isLt.trans_eq v.size.symm
    simp only [Access.lag,plan,tab_in _ _ b,tab_in _ _ l,Access.waitAt]
    rw [(g.walk k b).add]
    exact v.delay u (g.walk _ b) i le_rfl
  intro k b i m l a
  exact v.toOutline.constant (g.walk _ b) m a

theorem prepared : Exact z.1.1 (table z.1.1) :=
  exact_table v.proper (v.toOutline.unique u.masks)

theorem bound : fuel z.1.1 = pages z.1.1 + Z.length := by
  rw [fuel_eq]
  have h : live z.1.1 = x.shape.live := by
    rw [live,v.size,v.flips]
    rfl
  rw [h,u.live]

end Source

/-! One uniform time allowance for splitting, building both matrices, and executing the compressed solver. The height and expanded node count do not occur. -/
section
variable {δ : ℝ}

def charge (δ : ℝ) (n q k : ℕ) :=
  WideChoice.tariff (9/4+δ) (k+2*(q+k)+1) (n+2*(q+k)+1) * ((logFactor n:ℝ)+1)

theorem charge_nn (δ : ℝ) (n q k : ℕ) : 0 ≤ charge δ n q k :=
  mul_nonneg (WideChoice.nonneg ..) (by positivity)

theorem charge_mono (e : 0 < δ) {q q' n' k' : ℕ} (a : n ≤ n') (b : q ≤ q') (d : k ≤ k') :
    charge δ n q k ≤ charge δ n' q' k' := by
  unfold charge
  have v := logFactor_mono a
  refine mul_le_mul (WideChoice.increase (by linarith) (by omega) (by omega)) ?_
    (by positivity) (WideChoice.nonneg ..)
  gcongr

def account (δ : ℝ) (w : Plan) := charge δ (width w) (pages w) (live w).card

theorem work_account (w : Plan) (h : 0 < δ) : work w ≤ account δ w := by
  rw [work,account,charge,fuel_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (WideChoice.nonneg ..) (by simp))
  refine le_trans ?_ (WideChoice.cover (Nat.succ_pos _) (by linarith))
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [← Nat.cast_add_one]
    exact Nat.cast_le.mpr (by omega)
  · rw [← Nat.cast_add_one]
    exact Nat.cast_le.mpr (by omega)

theorem job_account (h : 0 < δ) (f : Access F H) (z : DataSet F H) :
    (f.job (assemble z)).cost (9/4+δ) ≤ account δ z.1.1 := by
  have l := logged_le z.1.1 (fuel z.1.1)
  change (table z.1.1).1 ≤ fuel z.1.1 at l
  rw [fuel_eq] at l
  rw [Job.cost,Grove.bill,Grove.mass,Grove.breadth]
  change WideChoice.tariff (9/4+δ) ((live z.1.1).card+2*(table z.1.1).1+1)
    (width z.1.1+2*(table z.1.1).1+1) * ((logFactor (width z.1.1):ℝ)+1) ≤ _
  exact mul_le_mul_of_nonneg_right
    (WideChoice.increase (by linarith) (by omega) (by omega)) (by positivity)

theorem Source.account (v : Source f x e s z)
    (u : Prepared x e r α π p s P₀ A₀ A Z W) :
    account δ z.1.1 = charge δ x.width (pages z.1.1) Z.length := by
  have b := v.bound u
  rw [fuel_eq] at b
  rw [Split.account,v.size,Nat.add_left_cancel b]

/-! Composition of the iterative splitter, the two tables, and the adaptive run solver, with a single time budget and a single output. -/
abbrev Record (F : Type) := Table × Pass F × Receipt F

def Access.compute (f : Access F H) (z : DataSet F H) : Record F :=
  let a := assemble z
  (a.2,f.arg a,(f.job a).collect (f.lag a))

theorem Elementary.paid_compute (h : Elementary f) (v : 0 < δ) (a : ι → DataSet F H)
    (ok : ∀ i, (f.job (assemble (a i))).shape.Sound) :
    Paid F a (fun i => f.compute (a i)) (fun i => account δ (a i).1.1) := by
  have g := (h.paid_preprocess a).mono (fun i => work_account (a i).1.1 v)
  have r := Job.paid_collect (square_product F δ v) (by linarith)
    (fun i => f.arg (assemble (a i))) ok
  exact g.fst.pair (g.snd.pair (g.snd.seq (r.mono (fun i => job_account v f (a i)))))

structure Done (f : Access F H) (x : Job F) (e : Fin n ≃ Fin x.width)
    (s : Fin n → ℤ) (Z : List (Fin n)) (z : DataSet F H) (b : Record F) : Prop where
  actual : b = f.compute z
  bound : b.1.1 ≤ pages z.1.1 + Z.length
  partition : Exact z.1.1 b.1
  marked : MarkedRuns (x.archive e) s b.1.1 (cut b.1) (len b.1)
  runs : ∃ e', Runs x e b.2.1.1 e' (cut b.1) (len b.1) b.2.1.2
  correct : Stored x e b.2.1.1 (cut b.1) (len b.1) b.2.2

theorem result (v : Source f x e s z) (a : Branched.Restart.Licensed x e s Z) :
    Done f x e s Z z (f.compute z) := by
  obtain ⟨b,α,π,q,P₀,A₀,A,W,u,r⟩ := a
  have l := v.prepared u
  have y := v.runs u l
  have c := v.toOutline.marked l
  exact ⟨rfl,l.count.trans_eq (v.bound u),l,c,⟨_,y⟩,y.stored u (r _ _ _ _ _ y c)⟩

end

end

end NR53.Postorder.Split
