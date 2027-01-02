import NR15.Tier.PcBuckets
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Finset
variable {I : Type*} {T : I → ℝ} {F : Type} [Field F] [DecidableEq F]
  {n m i j t u : ℕ} {f : Mem ℕ}

variable {A : Type}

theorem paid_distribute (a : I → ℕ × Mem ℕ) (b : Budget T)
    (v : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => distribute (a i).2 (a i).1) T := by
  have u := Fixed.var (F:=F) (X:=ℕ × Mem ℕ)
  exact u.fst.payScan
    (((Fixed.num 0).pair (Fixed.num 0).empty).empty)
    (show Fixed F (fun x : ((ℕ × Mem ℕ) × ℕ) × Mem Ids =>
      let t := x.1.1.2 x.1.2
      store x.2 t (pushId x.1.2 (x.2 t))) by wireStep) a b v

theorem paid_replace (a : I → Ids × Mem A × Mem A) (b : Budget T)
    (v : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => replaceAt (a i).1 (a i).2.1 (a i).2.2) T := by
  have u := Fixed.var (F:=F) (X:=Ids × Mem A × Mem A)
  have x := Fixed.var (F:=F) (X:=((Ids × Mem A × Mem A) × ℕ) × Mem A)
  have j := x.fst.fst.fst.snd.get x.fst.snd
  exact u.fst.fst.payScan u.snd.fst (x.snd.put j (x.fst.fst.snd.snd.get j)) a b v

abbrev Stamped (A : Type) := ℕ × Mem Ids × Mem A × Mem A × Mem A
abbrev Images (A : Type) := Mem A × Mem (Mem A)

def write (a : Stamped A) (t : ℕ) (x : Images A) : Images A :=
  let b := a.2.1 t
  (replaceAt b x.1 a.2.2.2.2, store x.2 t (replaceAt b x.1 a.2.2.2.1))

def stamp (a : Stamped A) := scan (a.2.2.1,fun _ => a.2.2.1) (write a)

abbrev Strip (A : Type) := (ℕ × ℕ) × Mem ℕ × Mem A × Mem A × Mem A
def stageOf (r : Strip A) : Stamped A :=
  (r.1.2, distribute r.2.1 r.1.1,r.2.2)

def launch (r : Strip A) := (stamp (stageOf r) r.1.2).2

theorem paid_write (r : I → (Stamped A × ℕ) × Images A) (b : Budget T)
    (l : ∀ i, (((r i).1.1.2.1 (r i).1.2).1 : ℝ) ≤ T i) :
    Paid F r (fun i => write (r i).1.1 (r i).1.2 (r i).2) T := by
  let x := Fixed.var (F:=F) (X:=(Stamped A × ℕ) × Images A)
  have a := x.fst.fst
  have g := ((a.snd.fst.get x.fst.snd).paid r b)
  have u := x.snd.fst.paid r b
  have e := (g.pair (u.pair (a.snd.snd.snd.snd.paid r b))).seq (paid_replace _ b l)
  have d := (g.pair (u.pair (a.snd.snd.snd.fst.paid r b))).seq (paid_replace _ b l)
  have t := Fixed.var (F:=F) (X:=(Mem (Mem A) × ℕ) × Mem A)
  exact e.pair (((x.snd.snd.pair x.fst.snd).paid r b |>.pair d).seq
    ((t.fst.fst.put t.fst.snd t.snd).paid _ b))

theorem paid_launch (r : I → Strip A) (b : Budget T)
    (l : ∀ i, ((r i).1.1:ℝ)+((r i).1.2:ℝ) ≤ T i) :
    Paid F r (fun i => launch (r i)) T := by
  have x := Fixed.var (F:=F) (X:=Strip A)
  have u := (x.fst.fst.pair x.snd.fst).paid r b
  have y := u.seq (paid_distribute _ b (fun i => le_trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (l i)))
  have g : Paid F r (fun i => stageOf (r i)) T :=
    (x.fst.snd.paid r b).pair (y.pair (x.snd.snd.paid r b))
  let v (i : I) (j : ℕ) := (((stageOf (r i)).2.1 j).1:ℝ)+1
  have m (i : I) : ∑ j ∈ range (r i).1.2, v i j ≤ 1*T i := by
    rw [one_mul]
    apply le_trans _ (l i)
    unfold v
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,←Nat.cast_sum]
    exact add_le_add (Nat.cast_le.mpr (budget_distribute ..)) le_rfl
  have a := Fixed.var (F:=F) (X:=Stamped A)
  have d : ∀ i j, j < (r i).1.2 → 1 ≤ v i j :=
    fun _ _ _ => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have z := a.snd.snd.fst
  have t := Paid.amortized (F:=F) (a:=fun i => stageOf (r i)) (n:=fun i => (r i).1.2)
    (s:=fun i => stamp (stageOf (r i))) b d 1 (by simpa only [Nat.cast_one] using m)
    (a.fst.paid _ b) ((z.pair z.empty).paid _ b)
    (paid_write _ (fun j => d _ _ j.2.isLt) (fun _ => le_add_of_nonneg_right zero_le_one))
  exact g.seq t.snd

end NR53.Recovery.Mid.Fir.Fast
