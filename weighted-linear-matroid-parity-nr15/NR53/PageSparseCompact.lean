import NR53.PageSparseInput
import NR53.PageSparsePacket

/-! From segment endpoints and field sums, execute the complete change of pivots and emit the full packet. The bound does not multiply the archive length by the width. -/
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

def bareRank (v : Ranking F) : Ranking F := (bare v.1,v.2)

theorem bare_ranks (v : Ranking F) (h : ProperRanks v) : ProperRanks (bareRank v) :=
  ⟨h.exact,h.last,h.blocks⟩

theorem bare_bids (v : Ranking F) : compactBids (bareRank v) = compactBids v := rfl

def readyData (z : Operand F) (S : Book F) :=
  (bareRank (ranks z.1 z.2),stops z.1 z.2,S)

def finalBill (δ : ℝ) (x : Job F) (d l : ℕ) :=
  charge δ x.width (4*d+2) l +
    ((↑(4*d+2+l:ℕ):ℝ)+1)*rankUnit x + bill x d l

theorem package (v : ValidInput lit x U) (e : 0 < δ) :
    let a := (lit,x)
    let B := finalBill δ x (rowSet x.width lit).card U.length
    account δ (build lit x) ≤ B ∧ rankBill (ranks lit x) ≤ B ∧ emission a U.length ≤ B := by
  have u := unit_budget x
  have g := v.result.2
  have b := bill_budget x (rowSet x.width lit).card U.length
  dsimp only
  unfold finalBill emission
  have c : 0 ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := charge_nn ..
  refine ⟨(v.charge_le e).trans ?_,?_,?_⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left c)
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr g) le_rfl) (zero_le_one.trans u)
  exact le_add_of_nonneg_left (by positivity)

theorem paid_final (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) :
    Paid F (fun i => readyData (a i) (S i))
      (fun i => ((a i).2.refreshed,(update (a i).1 (a i).2).1))
      (fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let D := fun i => readyData (a i) (S i)
  let B := fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=D) (T:=B)
  have k := q.fst.fst
  have r := q.fst.seq ((paid_ranks (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (ranking_valid (w i)))).mono
    (fun i => (package (w i) e).2.1))
  have r := r.congr (fun i => bare_bids (ranks (a i).1 (a i).2))
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have y : Paid F D E B :=
    (q.fst.snd.fst.pair (q.snd.fst.pair (k.fst.snd.fst.snd.pair (q.snd.snd.pair r)))).pair
      (k.snd.fst.pair k.snd.snd.snd)
  have m (i) : ((access F).job (assemble (E i))).shape.Sound := by
    unfold E
    rw [same_job (w i) (g i)]
    exact (w i).sound
  have j := y.seq (((elementary F).paid_compute e E m).mono (fun i => (package (w i) e).1))
  have b := j.congr (fun i => same_compute (w i) (g i))
  exact (k.pair b).seq ((paid_packet a Z w).mono (fun i => (package (w i) e).2.2))

/-! Compare adjacent row masks by scanning the precomputed list of row axes. Both predicates are false on every omitted coordinate. -/
def rowIds (lit : Mem Bool) (x : Job F) := enumerate lit x.width

def bits (x : Job F) (a : Ids) (k i : ℕ) := (x.flags k).2.2.2.2 (a.2 i)

def equalOn (x : Job F) (a : Ids) (k : ℕ) := masks (bits x a k) (bits x a (k+1)) a.1

def rowEnd (v : Operand F) (a : Ids) (k : ℕ) :=
  if decide (k+1 < v.2.count) then
    !(sameAt (v.1 (v.2.flags k).1) (v.1 (v.2.flags (k+1)).1) (equalOn v.2 a k))
  else true

theorem row_count (lit : Mem Bool) (x : Job F) : (rowIds lit x).1 = (rowSet x.width lit).card :=
  ((enumerate_spec lit x.width).named (P:=rowSet x.width lit) (fun i => by simp [rowSet]) rfl).1

theorem same_rows (lit : Mem Bool) (x : Job F) (k : ℕ) :
    equalOn x (rowIds lit x) k = equalRows lit x k := by
  have r : Lists lit x.width (rowIds lit x) := enumerate_spec _ _
  apply Bool.eq_iff_iff.mpr
  rw [equalOn,equalRows,masks_ok,masks_ok]
  constructor
  · intro h i
    by_cases b : lit i.val = true
    · obtain ⟨j,g,e⟩ := r.all _ i.isLt b
      simpa only [rowBits,b,Bool.true_and,bits,e] using h ⟨j,g⟩
    simp [rowBits,b]
  intro h i
  obtain ⟨l,q⟩ := r.valid _ i.isLt
  simpa only [rowBits,q,Bool.true_and,bits] using h ⟨_,l⟩

theorem row_match (v : Operand F) (k : ℕ) :
    rowEnd v (rowIds v.1 v.2) k = endsAt v.1 v.2 k := by
  rw [rowEnd,endsAt,same_rows]

/-! Detect the end of one group using only row coordinates and the two candidate pivots. -/
abbrev Mark (F : Type) := Operand F × Ids

def info (z : Operand F) : Mark F := (z,rowIds z.1 z.2)

theorem paid_end (a : ι → Mark F × ℕ) :
    Paid F a (fun i => rowEnd (a i).1.1 (a i).1.2 (a i).2)
      (fun i => line (a i).1.2.1) := by
  have w := Fixed.var (F:=F) (X:=Mark F × ℕ)
  have r := Fixed.var (F:=F) (X:=((Mark F × ℕ) × ℕ) × Bool)
  have z := r.fst.fst
  have i := z.fst.snd.snd.get r.fst.snd
  have t := z.fst.fst.snd.fst.snd.fst.snd
  have f := (t.get z.snd).snd.snd.snd.snd.get i
  have g := (t.get (z.snd.inc (.num 1))).snd.snd.snd.snd.get i
  have p := f.branch (g.branch r.snd (Fixed.bit false)) (g.branch (Fixed.bit false) r.snd)
  have h := w.fst.snd.fst
  have q := h.payScan (Fixed.bit true) p a (fun _ => line_pos _) (fun _ => line_size _)
  have l := w.fst.fst.snd.fst.snd.fst.snd
  have u := w.snd.inc (.num 1)
  have b := (u.lt w.fst.fst.snd.fst.fst).pair ((w.fst.fst.fst.get (l.get w.snd).fst).pair
    (w.fst.fst.fst.get (l.get u).fst))
  have y := Fixed.var (F:=F) (X:=(Bool × Bool × Bool) × Bool)
  have m := y.fst.snd
  have eq := m.fst.branch (m.snd.branch y.snd (Fixed.bit false))
    (m.snd.branch (Fixed.bit false) y.snd)
  exact ((b.paid a (fun _ => line_pos _)).pair q).thenFixed
    (y.fst.fst.branch eq.neg (Fixed.bit true)) (fun _ => line_pos _)

def rowBill (x : Job F) (d : ℕ) := line x.width + x.count*line d

theorem row_budget (x : Job F) (d : ℕ) : 1 ≤ rowBill x d :=
  (line_pos _).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (line_pos _))))

theorem row_count_le (x : Job F) (d : ℕ) : (x.count:ℝ) ≤ rowBill x d :=
  le_add_of_nonneg_of_le (zero_le_one.trans (line_pos _)) (le_mul_of_one_le_right (by positivity) (line_pos _))

end Compressed
end Pages

end NR53.Postorder.Split
