import WLMI.ThreadBits.SparseEdits
import WLMI.Arrays.RibbonRangeCost

/-! # Plain balanced partial sum trees incur no priced scalar operation -/
noncomputable section
namespace WLMI.ThreadBits.TotalTrees
open WLMI.SumTree WLMI.Model
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K]
    {k l n m a b t u : ℕ} {A : Store K m t a} {B : Store K n u b}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Plain (A : Store K m t a) : Prop where
  make : plain (tree A.make.program) = true
  change : plain (tree A.change.program) = true
  peek : plain (tree A.peek.program) = true

  tally : plain (tree A.tally.program) = true

theorem Plain.limit (ha : Plain A) (ht : t ≤ u) (hb : a ≤ b) :
    Plain (A.limit ht hb) :=
  ⟨ha.make,ha.change,ha.peek,ha.tally⟩

theorem leaf : Plain (SumTree.leaf (K:=K)) := ⟨rfl,rfl,rfl,rfl⟩

theorem combine (ha : Plain A) (hb : Plain B) :
    Plain (SumTree.combine A B) := by
  have hn : plain (tree (nodeCode A B).program) = true :=
    fork (cat (fork (cat rfl ha.tally) (cat rfl hb.tally)) rfl) rfl
  exact ⟨cat (fork (cat rfl ha.make) (cat rfl hb.make)) hn,
    Trees.plain_sum rfl (cat (fork (cat rfl ha.change) rfl) hn)
      (cat (fork rfl (cat rfl hb.change)) hn),
    Trees.plain_sum rfl (cat rfl ha.peek)
      (cat (fork (cat rfl ha.tally) (cat rfl hb.peek)) rfl),rfl⟩

theorem transport (hn : m=n) (ha : t=u)
    {e : Store K m t a = Store K n u a}
    {B : Store K n u a} (h : Plain B) :
    Plain (e.mpr B) := by
  subst n u
  exact h

theorem balanced (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Plain (SumTree.balanced (K:=K) k hp hm) := by
  induction k generalizing m with
  | zero =>
    have : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    exact leaf.limit _ _
  | succ k ih =>
    by_cases hn : m = 1
    · subst m
      exact leaf.limit _ _
    · rw [pow_succ] at hm
      let c := m/2
      let e := m-c
      have ec : 0 < c := by unfold c; omega
      have ee : 0 < e := by unfold e c; omega
      have hc : c ≤ 2^k := by unfold c; omega
      have he : e ≤ 2^k := by unfold e c; omega
      have hx : m = c+e := by unfold e c; omega
      have p := combine (ih ec hc) (ih ee he)
      unfold SumTree.balanced
      simp only [Nat.recAux, dite_eq_right hn]
      apply transport hx (congrArg (fun w => 200*(k+1+1)*w) hx)
      exact p.limit _ _

variable {d h : ℕ} {T : Ribbon.Forest K n h}

theorem Plain.strand (hp : Plain T) (l : ℕ) :
    plain (tree (Ribbon.strandCode T (l:=l)).program) = true := by
  change plain (Twin.Tree.table l _) = true
  rw [plain]; exact cat rfl hp.make

theorem Plain.load (hp : Plain T) (l d : ℕ) :
    plain (tree (Ribbon.loadCode T (d:=d) (l:=l)).program) = true := by
  change plain (Twin.Tree.table d _) = true
  rw [plain]; exact cat rfl (hp.strand l)

theorem Plain.erase (hp : Plain T) (l d : ℕ) :
    plain (tree (Ribbon.eraseCode T (d:=d) (l:=l)).program) = true := by
  change plain (Twin.Tree.table d (.table l _)) = true
  rw [plain,plain]; exact cat rfl hp.change

theorem Plain.plant (hp : Plain T) (l d : ℕ) :
    plain (tree (Ribbon.plantCode T (d:=d) (l:=l)).program) = true :=
  cat (fork rfl (fork rfl (cat rfl (hp.strand l)))) Pending.change_plain

end WLMI.ThreadBits.TotalTrees
end
