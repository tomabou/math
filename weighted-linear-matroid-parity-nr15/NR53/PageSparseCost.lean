import NR53.PageSparseSeek
import NR53.PageSparseFill
import NR53.PageSparseCells

/-! Implement the endpoint predicate by constant-time scalar reads, and charge the executable bisection. -/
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

abbrev Query (F : Type) := (Draft F × ℕ) × ℕ

theorem fixed_test {X : Type} {b : X → Draft F} {u v t : X → ℕ}
    (y : Fixed F b) (k : Fixed F u) (i : Fixed F v) (j : Fixed F t) :
    Fixed F (fun x => test (b x) (u x) (v x) (t x)) := by
  have a := y.snd.fst.snd
  have l := (a.get k).snd
  have r := (a.get (k.inc (.num 1))).snd
  have h := (r.dec l).dec (.num 1)
  have g := y.fst.fst.snd.fst.snd
  have c := (g.get (l.inc j)).snd.snd
  have e := (c.fst.minus (g.get l).snd.snd.fst).plus c.snd.fst
  have p := ((y.snd.snd.fst.snd.get i).get k).fst
  exact (j.lt h).branch ((e.plus e).le p).neg (.bit true)

def seekTime (y : Draft F) := (logFactor y.1.count:ℝ)

theorem seek_budget (y : Draft F) : 1 ≤ seekTime y := by
  unfold seekTime;exact_mod_cast logFactor_pos _

theorem paid_position (q : ι → Query F) :
    Paid F q (fun i => whereAt (q i).1.1 (q i).1.2 (q i).2) (fun i => seekTime (q i).1.1) := by
  have u := Fixed.var (F:=F) (X:=Query F)
  have g := Fixed.var (F:=F) (X:=Query F × ℕ)
  have c := fixed_test g.fst.fst.fst g.fst.fst.snd g.fst.snd g.snd
  have k := Bisect.paid (a:=q) (f:=fun i => test (q i).1.1 (q i).1.2 (q i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.fst.fst.fst.fst
    (c.paid (fun j : ι × ℕ => (q j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  have s := Fixed.var (F:=F) (X:=Query F × ℕ)
  have b : Budget (fun i => seekTime (q i).1.1) := fun _ => seek_budget _
  exact (Paid.input.pair k).thenFixed
    (((s.fst.fst.fst.snd.fst.snd.get s.fst.fst.snd).snd).inc s.snd) b

/-! A paid scalar update in the output table, even when the returned position lies outside the intended interval. -/
theorem seed_fixed (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun q : Draft F × ℕ => seed q.1 q.2) := by
  have y := Fixed.var (F:=F) (X:=Draft F × ℕ)
  have k := y.fst.snd.snd.snd.get y.snd
  have p := (y.fst.snd.snd.fst.fst.get k).fst
  have z := (Fixed.lit (0:F) (X:=Draft F × ℕ)).empty
  exact (p.lt y.fst.fst.fst.snd.fst.fst).branch (z.put p (.lit 1)) z

theorem fixed_write {X : Type} {q : X → Draft F} {s : X → Grid F} {u v : X → ℕ}
    (y : Fixed F q) (b : Fixed F s) (o : Fixed F u) (i : Fixed F v) :
    Fixed F (fun j => write (q j) (s j) (u j) (v j)) := by
  have c := fixed_read y o i
  exact ((o.lt y.fst.fst.fst).both (i.lt y.fst.fst.snd.fst.fst)).branch
    (b.put o ((b.get o).put i c)) b

abbrev State (F : Type) := (Draft F × ℕ) × Grid F

def step (z : State F) :=
  write z.1.1 z.2 (target z.1.1 z.1.2) (z.1.2%z.1.1.1.width)

theorem paid_step (z : ι → State F) :
    Paid F z (fun j => step (z j)) (fun j => seekTime (z j).1.1) := by
  have g := Fixed.var (F:=F) (X:=State F)
  have l := g.fst.fst.fst.fst.snd.fst.fst
  have r := (g.fst.fst.pair (g.fst.snd.quot l)).pair (g.fst.snd.rem l)
  have b : Budget (fun j => seekTime (z j).1.1) := fun _ => seek_budget _
  have a := Fixed.var (F:=F) (X:=State F × ℕ)
  have m := a.fst.fst.fst.fst.fst.snd.fst.fst
  exact (Paid.input.pair ((r.paid z b).seq (paid_position _))).thenFixed
    (fixed_write a.fst.fst.fst a.fst.snd a.snd (a.fst.fst.snd.rem m)) b

/-! All coefficients of the reconstructed packet from the split result in count + interval count times width times logarithmic time. -/
def cellTime (y : Draft F) :=
  ((y.1.count:ℝ)+1) + (length y:ℝ)*seekTime y

theorem cell_base (y : Draft F) : (y.1.count:ℝ)+1 ≤ cellTime y :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (seek_budget y)))

theorem cell_budget (y : Draft F) : 1 ≤ cellTime y :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (cell_base y)

theorem paid_cells (a : ι → Draft F) :
    Paid F a (fun i => cells (a i)) (fun i => cellTime (a i)) := by
  have h : Budget (fun i => cellTime (a i)) := fun _ => cell_budget _
  have b : Budget (fun i => seekTime (a i)) := fun _ => seek_budget _
  have n := Fixed.var (F:=F) (X:=Draft F)
  apply Paid.loop (s:=fun i => fill (a i)) (n:=fun i => length (a i)) h b 1 _
    ((n.snd.fst.fst.times n.fst.fst.snd.fst.fst).paid a h)
  · exact n.fst.fst.fst.payTab (Fixed.lit 0).empty (seed_fixed F) a h
      (fun i => (le_add_of_nonneg_right zero_le_one).trans (cell_base _))
  · exact paid_step _
  intro i
  rw [Nat.cast_one,one_mul,cellTime]
  exact le_add_of_nonneg_left (by positivity)

def limit (x : Job F) (q : ℕ) :=
  (x.count:ℝ)+1+(q:ℝ)*x.width*logFactor x.count

/-- The physical input can omit every old coefficient. -/
def bare (x : Job F) : Job F := ((x.count,x.1.2.1,fun _ _ => 0),x.2)

def thin (v : Operand F) : Operand F := (v.1,bare v.2)

theorem bare_cells (x : Job F) (b : Record F) :
    cells (draft (bare x) b) = cells (draft x b) := rfl

theorem paid_restored (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => draft (bare (a i).2) (update (a i).1 (a i).2))
      (fun i => (a i).2.newCols)
      (fun i => limit (a i).2 (4*(rowSet (a i).2.width (a i).1).card + 2 + (Z i).length)) := by
  apply ((paid_cells (fun i => draft (bare (a i).2) (update (a i).1 (a i).2))).congr
    (fun i => (bare_cells _ _).trans (output_cells (w i)))).mono
  intro i
  unfold cellTime length seekTime limit
  dsimp only [draft,bare]
  rw [Nat.cast_mul]
  have m := (w i).result.2
  gcongr

end Compressed
end Pages

end NR53.Postorder.Split
