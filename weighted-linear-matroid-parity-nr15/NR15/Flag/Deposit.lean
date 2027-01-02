import NR15.Flag.Clocks

/-! Write each contact to its first common node. This has exactly
the same memory representation as NR53.Nested.Grove.distribute. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Contact
open NR53 Nested Grove Contacts
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

abbrev Store (F : Type) := (Page F × ℕ) × Mem (Grid F)
def dest (x : Store F) := tag x.1.1 (x.1.2/Batch.t x.1.1.1) (x.1.2%Batch.t x.1.1.1)

theorem fixed_destination :
    Fixed F (fun z : Store F × ℕ =>
      let p := z.1.1.1
      trial p.1 p.2.1 (z.1.1.2/Batch.t p.1) (z.1.1.2%Batch.t p.1) z.2) := by
  have v := Fixed.var (F:=F) (X:=Store F × ℕ)
  have p := v.fst.fst.fst
  have l := p.fst.fst.snd
  have i := v.fst.fst.snd.quot l
  have j := v.fst.fst.snd.rem l
  have a := p.snd.fst.get v.snd
  have b := a.fst.get i
  have c := a.snd.get j
  have m := ((b.atMost c).by_test c b).congr (fun _ => (max_def ..).symm)
  have s := p.fst.snd.snd.snd.snd
  have q := ((s.fst.get m).get i).both ((s.snd.get m).get j)
  exact q.branch m p.fst.fst.fst

theorem fixed_scatter :
    Fixed F (fun z : Store F × ℕ =>
      let p := z.1.1.1
      save p (z.1.1.2/Batch.t p.1) (z.1.1.2%Batch.t p.1) z.2 z.1.2) := by
  have v := Fixed.var (F:=F) (X:=Store F × ℕ)
  have p := v.fst.fst.fst
  have i := v.fst.fst.snd.quot p.fst.fst.snd
  have j := v.fst.fst.snd.rem p.fst.fst.snd
  have b := p.fst.snd.snd.snd.fst.get v.snd
  have e := ((p.snd.snd.snd.get b).get i).get j
  have y := v.fst.snd
  have u := y.get v.snd
  exact y.put v.snd (u.put i ((u.get i).put j e))

theorem paid_deposit (x : I → Store F) (u : ∀ i, 0 < (x i).1.1.2.2.1) :
    Paid F x (fun i => deposit (x i).1.1 (x i).1.2 (x i).2)
      (fun i => ((x i).1.1.2.2.1:ℝ)) := by
  have b := Budget.of_nat u
  have p := (Fixed.var (F:=F) (X:=Store F)).fst.fst
  have d : Paid F x (fun i => dest (x i)) (fun i => ((x i).1.1.2.2.1:ℝ)) :=
    p.fst.fst.fst.minimum p.snd.snd.fst fixed_destination x b (fun _ => le_rfl)
  exact (Paid.input.pair d).thenFixed fixed_scatter b

theorem paid_distribute (a : 0 < δ) (x : I → Request F) (s : I → ℕ)
    (v : ∀ i, Fit (x i) (s i)) :
    Paid F x (fun i => distribute (x i).1) (fun i => price δ (x i) (s i)) := by
  let y := fun i => page (x i).1
  let n := fun i => row (x i) * col (x i)
  let L := fun i => Batch.layers (x i).1
  let t := fun i => price δ (x i) (s i)
  have e (i) : 0 < L i := Nat.succ_pos _
  have u : Budget (fun i => (L i:ℝ)) := Budget.of_nat e
  have b : Budget t := fun i => one_le_mul_of_one_le_of_one_le (u i) ((v i).budget a.le)
  have w := (Fixed.var (F:=F) (X:=Page F)).fst.fst
  apply (paid_page a x s v).seq
  refine Paid.loop (n:=n) (s:=fun i => loop (y i)) b u 1 ?_
    ((w.fst.times w.snd).paid _ b) ((Fixed.lit 0).empty.empty.empty.paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul,mul_comm]
    have m := (v i).area a.le
    rw [← Nat.cast_mul] at m
    exact mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (L i))
  exact paid_deposit _ (fun j : Tick n => e j.1)
theorem recovered {x : Request F} {s i j r c k : ℕ} {w : Grove}
    (v : Fit x s) (g : Ranks x.1 w)
    (l : r < row x) (p : c < col x)
    (u : w.ListsAxis (Batch.rows x.1) r i)
    (z : w.ListsAxis (Batch.cols x.1) c j)
    (b : w.First k i j) (t : ℕ) :
    distribute x.1 t r c = if t = k then step x k r c else 0 :=
  g.read_at v.ready l p u z b t
end NR15.Flag.Contact
