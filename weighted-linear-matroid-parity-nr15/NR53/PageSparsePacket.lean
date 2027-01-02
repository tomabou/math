import NR53.PageSparseCost
import NR53.PageSparseMarked

/-! Only one scan is required for the owner map. The split output is kept by its array handle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

def assembling (x : Job F) := (x.count:ℝ)+1

theorem assembling_budget (x : Job F) : 1 ≤ assembling x := le_add_of_nonneg_left (by positivity)

theorem count_le (x : Job F) : (x.count:ℝ) ≤ assembling x := le_add_of_nonneg_right zero_le_one

theorem paid_draft (a : ι → Job F × Record F) :
    Paid F a (fun i => draft (a i).1 (a i).2) (fun i => assembling (a i).1) := by
  have w := Fixed.var (F:=F) (X:=Job F × Record F)
  have r := Fixed.var (F:=F) (X:=((Job F × Record F) × ℕ) × Mem ℕ)
  have k := r.snd.get r.fst.snd
  have next := k.inc (.num 1)
  have l := (r.fst.fst.snd.fst.snd.get next).snd
  have step := r.fst.snd.inc (.num 1)
  have g := r.snd.put step ((l.eq step).branch next k)
  have b : Budget (fun i => assembling (a i).1) := fun _ => assembling_budget _
  have t := w.paid a b
  have q := w.fst.fst.fst.payScan (Fixed.num 0).empty g a b (fun _ => count_le _)
  exact t.fst.pair (t.snd.fst.pair (t.snd.snd.snd.fst.pair q))

def bill (x : Job F) (d l : ℕ) :=
  limit x (4*d+2+l) + ((x.width:ℝ)+1) + (x.count:ℝ)*((l:ℝ)+1)

theorem assembling_le (x : Job F) (d l : ℕ) : assembling x ≤ bill x d l := by
  unfold bill limit assembling
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_trans
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem bill_budget (x : Job F) (d l : ℕ) : 1 ≤ bill x d l :=
  (assembling_budget _).trans (assembling_le ..)

theorem make_ready (a : ι → Draft F) (d l : ι → ℕ) :
    Paid F a (fun i => (a i,marked (a i).1))
      (fun i => bill (a i).1 (d i) (l i)) := by
  have y := Fixed.var (F:=F) (X:=Draft F)
  have t := Fixed.var (F:=F) (X:=Draft F × ℕ)
  have b : Budget (fun i => bill (a i).1 (d i) (l i)) := fun _ => bill_budget ..
  refine Paid.input.pair (y.fst.fst.snd.fst.fst.enumerate
    (t.fst.fst.snd.snd.fst.get t.snd) a b ?_)
  intro i
  unfold bill limit
  exact le_trans (le_add_of_nonneg_right zero_le_one)
    (le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity)))

/-! Compute a complete directive without scanning the unmarked axes. -/
abbrev FlagTask (F : Type) := (Draft F × Ids) × ℕ

def flag (z : FlagTask F) : Directive :=
  let y := z.1.1
  let f := y.1.flags z.2
  (pin y z.2,fun _ => 0,f.2.2.1 - sparseSpent y.1 z.1.2 z.2,f.2.2.2.1,f.2.2.2.2)

theorem flag_eq (y : Draft F) (k : ℕ) : flag ((y,marked y.1),k) = decoded y k := by
  dsimp only [flag]
  rw [spent_eq]
  rfl

theorem paid_flag (a : ι → FlagTask F) :
    Paid F a (fun i => flag (a i)) (fun i => ((a i).1.2.1:ℝ)+1) := by
  have b : Budget (fun i => ((a i).1.2.1:ℝ)+1) := fun _ => le_add_of_nonneg_left (by positivity)
  have w := Fixed.var (F:=F) (X:=FlagTask F)
  have t := Fixed.var (F:=F) (X:=(FlagTask F × ℕ) × ℤ)
  have i := t.fst.fst.fst.snd.snd.get t.fst.snd
  have j := t.fst.fst.fst.fst.fst
  have p := (j.fst.snd.fst.snd.get t.fst.fst.snd).snd.snd.snd.snd.get i
  have q := w.fst.snd.fst.payScan (.int 0)
    (t.snd.plus (p.branch (j.snd.fst.get i) (.int 0))) a b
    (fun i => le_add_of_nonneg_right zero_le_one)
  have y := Fixed.var (F:=F) (X:=FlagTask F × ℤ)
  have u := y.fst.fst.fst.snd.snd
  have r := (u.fst.fst.get (u.snd.get y.fst.snd)).fst
  have f := (y.fst.fst.fst.fst.fst.snd.fst.snd.get y.fst.snd).snd.snd
  exact (Paid.input.pair q).thenFixed (r.pair ((Fixed.int 0).empty.pair
    ((f.fst.minus y.snd).pair f.snd))) b

/-! All price corrections share the one list of changed coordinates. No list search is performed for an unmarked coordinate. -/
def flagGrid (y : Draft F) :=
  tab ((0,(fun _ => 0),0,0,fun _ => false) : Directive) y.1.count (decoded y)

theorem paid_flags (a : ι → Draft F) (d l : ι → ℕ)
    (f : ∀ i, (marked (a i).1).1 = l i) :
    Paid F a (fun i => flagGrid (a i)) (fun i => bill (a i).1 (d i) (l i)) := by
  let s := fun i => (a i,marked (a i).1)
  let n := fun i => (a i).1.count
  let U := fun i => ((s i).2.1:ℝ)+1
  let T := fun i => bill (a i).1 (d i) (l i)
  have h : Budget T := fun _ => bill_budget ..
  have b : Budget U := fun _ => le_add_of_nonneg_left (by positivity)
  have z (i) : (n i:ℝ)*U i ≤ ((1:ℕ):ℝ)*T i := by
    unfold U s n T
    rw [f,Nat.cast_one,one_mul,bill]
    exact le_add_of_nonneg_left (by unfold limit;positivity)
  have p := Paid.input (F:=F) (a:=s) (T:=T)
  have c : Fixed F (fun _ : Draft F × Ids => ((0,fun _ => 0,0,0,fun _ => false) : Directive)) :=
    (Fixed.num 0).pair ((Fixed.int 0).empty.pair
      ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  apply (make_ready a d l).seq
  refine Paid.tabulate (n:=n) (base:=fun _ => ((0,fun _ => 0,0,0,fun _ => false) : Directive))
    (f:=fun i => decoded (a i)) h b 1 z p.fst.fst.fst.fst (c.paid s h) ?_
  exact (paid_flag (fun j : Tick n => (s j.1,j.2.val))).congr
    (fun j => flag_eq (a j.1) j.2.val)

/-! Return exactly the original array-valued packet from the compressed update, with no product of the record count and the full width. -/
def source (z : Operand F) := (bare z.2,update z.1 z.2)

def emission (z : Operand F) (l : ℕ) := bill z.2 (rowSet z.2.width z.1).card l

theorem bare_marks (x : Job F) : marked (bare x) = marked x := rfl

theorem bare_flags (x : Job F) (b : Record F) :
    flagGrid (draft (bare x) b) = flagGrid (draft x b) := rfl

theorem paid_packet (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => source (a i))
      (fun i => ((a i).2.refreshed,(update (a i).1 (a i).2).1))
      (fun i => emission (a i) (Z i).length) := by
  let l := fun i => (Z i).length
  let h := fun i => (rowSet (a i).2.width (a i).1).card
  let t := fun i => draft (bare (a i).2) (update (a i).1 (a i).2)
  let b := fun i => emission (a i) (l i)
  have u := Paid.input (F:=F) (a:=fun i => source (a i)) (T:=b)
  have q : Paid F (fun i => source (a i)) t b :=
    (paid_draft _).mono (fun _ => assembling_le ..)
  have g := q.seq (paid_flags t h l (fun i => (congrArg Prod.fst (bare_marks (a i).2)).trans (marked_count (w i))))
  have e := q.seq ((paid_restored a Z w).mono (U:=b) (fun i => by
    unfold b emission bill l
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))))
  have k : ∀ i, flagGrid (t i) = (a i).2.newFlags := fun i =>
    (bare_flags _ _).trans (congrArg (fun z : Replace.Packet F => z.2.1.2) (reproduce (w i)))
  exact (u.fst.fst.fst.pair ((u.fst.fst.snd.fst.fst.pair (g.congr k)).pair e)).pair u.snd.fst

end Compressed
end Pages

end NR53.Postorder.Split
