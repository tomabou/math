import NR53.PageSparseBare
import NR53.TileSlices

/-! The boundary searches produce a reusable, flat directory of possible non-pivot entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split.Pages.Compressed
open NR53.Postorder.Split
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
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

def guide (y : Draft F) := tab 0 (length y) (target y)

def spots (a : Operand F) := guide (draft a.2 (update a.1 a.2))

theorem guide_read (y : Draft F) (b : k < y.2.1.1) (e : i < y.1.width) :
    guide y (k*y.1.width+i) = whereAt y k i := by
  have h := Nat.mul_le_mul_right y.1.width b
  rw [Nat.succ_mul] at h
  rw [guide,tab_in _ _ (show k*y.1.width+i < length y from by unfold length;omega),target]
  rw [Nat.mul_comm k,Nat.mul_add_div (by omega : 0 < y.1.width),Nat.div_eq_of_lt e,
    Nat.mul_add_mod,Nat.mod_eq_of_lt e,Nat.add_zero]

theorem paid_guide (a : ι → Draft F) :
    Paid F a (fun i => guide (a i)) (fun i => cellTime (a i)) := by
  have b : Budget (fun i => cellTime (a i)) := fun _ => cell_budget _
  have r : Budget (fun i => seekTime (a i)) := fun _ => seek_budget _
  have z (i) : (length (a i):ℝ)*seekTime (a i) ≤ ((1:ℕ):ℝ)*cellTime (a i) := by
    rw [Nat.cast_one,one_mul,cellTime];exact le_add_of_nonneg_left (by positivity)
  have y := Fixed.var (F:=F) (X:=Draft F)
  refine Paid.tabulate (n:=fun i => length (a i)) (base:=fun _ => 0)
    (f:=fun i => target (a i)) b r 1 z ((y.snd.fst.fst.times y.fst.fst.snd.fst.fst).paid a b)
    ((Fixed.num 0).paid a b) ?_
  have u := Fixed.var (F:=F) (X:=Draft F × ℕ)
  have l := u.fst.fst.fst.snd.fst.fst
  have p := (u.fst.pair (u.snd.quot l)).pair (u.snd.rem l)
  exact (p.paid (fun j : Tick (fun i => length (a i)) => (a j.1,j.2.val))
    (fun _ => seek_budget _)).seq (paid_position _)

theorem paid_spots (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => source (a i)) (fun i => spots (a i))
      (fun i => emission (a i) (Z i).length) := by
  let t := fun i => draft (bare (a i).2) (update (a i).1 (a i).2)
  let b := fun i => emission (a i) (Z i).length
  have q : Paid F (fun i => source (a i)) t b :=
    (paid_draft _).mono (fun _ => assembling_le ..)
  refine q.seq ((paid_guide t).mono (fun i => ?_))
  unfold cellTime t length seekTime b emission bill limit
  dsimp only [draft,bare]
  rw [Nat.cast_mul]
  have m := (w i).result.2
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  gcongr

/-! A non-pivot survives at just the indexed location in its own interval. -/
section
open Contacts.Remap

def Tracks (q : Replace.Packet F) (t : Table) (p : Mem ℕ) : Prop :=
  ∀ k < t.1, ∀ o, cut t k ≤ o → o < cut t (k+1) → ∀ i < q.2.1.1,
    i ≠ (q.2.1.2 o).1 → q.2.2 o i ≠ 0 → p (k*q.2.1.1+i) = o

theorem assigned (v : ValidInput lit x U) (b : k < (update lit x).1.1)
    (q : cut (update lit x).1 k ≤ o) (h : o < cut (update lit x).1 (k+1)) :
    assign (update lit x).1 x.count o = k := by
  let z := update lit x
  have g := Runs.from_update v
  have y := h.trans_le (g.upper b)
  have d := v.result.1.partition
  rw [has_index z.1 y.le]
  obtain ⟨a,t,u⟩ := locate d (y.trans_eq g.last.symm)
  apply le_antisymm
  · by_contra! e
    exact h.not_ge ((g.mono e a.le).trans t)
  by_contra! e
  exact u.not_ge ((g.mono e b.le).trans q)

theorem correct_spots (v : ValidInput lit x U) :
    Tracks x.refreshed (update lit x).1 (spots (lit,x)) := by
  intro k b o q h i a e l
  have g := assigned v b q h
  have y := h.trans_le ((Runs.from_update v).upper b)
  let z := draft x (update lit x)
  have t : pin z o = (x.newFlags o).1 := congrArg Prod.fst (decoded_at v y)
  have m : readCell z o i = x.newCols o i := read_at v y ⟨i,a⟩
  have j := exact_cover v o y i (show i ≠ pin z o from t.symm ▸ e)
    (show readCell z o i ≠ 0 by rw [m];exact l)
  have r : z.2.2.2 o = k := g
  change guide z (k*z.1.width+i) = o
  rw [guide_read z b a,← r]
  exact j.2

end

end NR53.Postorder.Split.Pages.Compressed
