import NR15.Flag.Dimensions
import NR53.ScanIds
import NR53.Product

/-! LF8, short side. Each scalar query reads only the actual list
of contributing rows. There is no scan of the inner dimension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Short
open Finset NR53
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {n k i j : ℕ} {T : I → ℝ}

/-- Same representation as NR53.Windows.Pending.Piece. -/
abbrev Piece (F : Type) := ℕ × Grid Bool × Grid F × Grid F × Mem Ids
abbrev Input (F : Type) := (ℕ × ℕ) × Piece F
abbrev At (F : Type) := (Input F × ℕ) × ℕ

def ids (x : Input F) (i : ℕ) : Ids := x.2.2.2.2.2 i
def value (x : Input F) (i j k : ℕ) :=
  let t := (ids x i).2 k
  x.2.2.2.1 i t * x.2.2.2.2.1 t j

def query (x : Input F) (i j : ℕ) :=
  ∑ k : Fin (ids x i).1, value x i j k.val

def run (x : Input F) := rectangle x.1.1 x.1.2 (query x)

structure Ready (x : Input F) : Prop where
  records : ∀ i < x.1.1, Lists (fun t => x.2.2.1 t i) x.2.1 (ids x i)
  support : ∀ i < x.1.1, ∀ t < x.2.1, x.2.2.2.1 i t ≠ 0 → x.2.2.1 t i = true

theorem correct {x : Input F} (a : Ready x) (hi : i < x.1.1) (hj : j < x.1.2) :
    run x i j = dot x.2.2.2.1 x.2.2.2.2.1 x.2.1 i j := by
  rw [run,rectangle_in _ hi hj,query,dot]
  let d := a.records _ hi
  let g := fun k : Fin (ids x i).1 => (⟨(ids x i).2 k.val,(d.valid k k.isLt).1⟩ : Fin x.2.1)
  refine Fintype.sum_of_injective g (fun k l eq =>
    Fin.ext (d.inject _ k.isLt _ l.isLt (congrArg Fin.val eq))) _ _ ?_ (fun _ => rfl)
  intro t ht
  by_contra ne
  obtain ⟨k,hk,v⟩ := d.all _ t.isLt (a.support _ hi _ t.isLt (left_ne_zero_of_mul ne))
  exact ht ⟨⟨k,hk⟩,Fin.ext v⟩

theorem scanned (x : Input F) (i j n : ℕ) :
    scan (0:F) (fun k z => z + value x i j k) n =
      ∑ k : Fin n, value x i j k.val := by
  rw [Fin.sum_univ_eq_sum_range (value x i j)]
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

theorem paid_query (z : I → At F) (b : Budget T)
    (d : ∀ i, ((ids (z i).1.1 (z i).1.2).1 : ℝ) ≤ T i) :
    Paid F z (fun i => query (z i).1.1 (z i).1.2 (z i).2) T := by
  have f := Fixed.var (F:=F) (X:=At F)
  have u := f.fst.fst.snd.snd.snd
  have l := u.snd.snd.get f.fst.snd
  have z' := Fixed.var (F:=F) (X:=(At F × ℕ) × F)
  have i := z'.fst.fst
  have k := (i.seq l.snd).get z'.fst.snd
  have a := ((i.seq u.fst).get i.fst.snd).get k
  have y := ((i.seq u.snd.fst).get k).get i.snd
  exact (l.fst.payScan (.lit 0) (z'.snd.add (a.mul y)) z b d).congr
    (fun j => scanned (z j).1.1 (z j).1.2 (z j).2 _)

/-- Both output dimensions are positive in calls from the flag update.
An empty update is handled by the outer loop. -/
theorem paid_run (x : I → Input F) (w : I → ℕ)
    (a : ∀ i, 0 < (x i).1.1) (b : ∀ i, 0 < (x i).1.2)
    (d : ∀ i, ∀ j < (x i).1.1, (ids (x i) j).1 ≤ w i) :
    Paid F x (fun i => run (x i))
      (fun i => (((x i).1.2*(x i).1.1*(w i+1):ℕ):ℝ)) := by
  let n := fun i => (x i).1.1
  let m := fun i => (x i).1.2
  let t := fun i => ((m i*n i*(w i+1):ℕ):ℝ)
  let u := fun i => ((m i*(w i+1):ℕ):ℝ)
  have bt : Budget t := fun i =>
    Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos (b i) (a i)) (Nat.succ_pos _))
  have bu : Budget u := fun i =>
    Nat.one_le_cast.mpr (Nat.mul_pos (b i) (Nat.succ_pos _))
  let q := fun j : Tick n => (x j.1,j.2.val)
  have v := Fixed.var (F:=F) (X:=Input F)
  have e : Paid F x n t := v.fst.fst.paid x bt
  refine Paid.tabulate (n:=n) (f:=fun i j => tab 0 (m i) (query (x i) j))
    bt bu 1 (fun i => by unfold u n m; push_cast; ring_nf; exact le_rfl)
    e ((Fixed.lit 0).empty.paid x bt) ?_
  have p : Budget (fun i : Tick n => ((w i.1+1:ℕ):ℝ)) :=
    fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have b' : Budget (fun i : Tick n => u i.1) := fun i => bu i.1
  have c := (Fixed.var (F:=F) (X:=Input F × ℕ)).fst.fst.snd
  refine Paid.tabulate (n:=fun i : Tick n => m i.1)
    (f:=fun i j => query (x i.1) i.2.val j)
    b' p 1 (fun i => by unfold u; push_cast; ring_nf; exact le_rfl)
    (c.paid q b') ((Fixed.lit 0).paid q b') ?_
  exact paid_query _ (fun i => p i.1)
    (fun i => Nat.cast_le.mpr ((d _ _ i.1.2.isLt).trans (Nat.le_succ _)))

end NR15.Flag.Short
