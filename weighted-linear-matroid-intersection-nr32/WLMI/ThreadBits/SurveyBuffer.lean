import WLMI.ThreadBits.SurveyEasy
import WLMI.ThreadBits.SketchBalanced
import WLMI.Arrays.Buffer

/-! # Plain balanced buffers incur no priced scalar operation -/
noncomputable section
namespace WLMI.ThreadBits.Scanning.Buffers
open WLMI.Buffer WLMI.Model
open WLMI.Twin (tree)
variable {K X : Type} [Field K] [DecidableEq K]
    {k l n m a b t u : ℕ} {A : Store K X m t a} {B : Store K X n u b}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Plain (A : Store K X m t a) : Prop where
  make : clean (tree A.make.program) = true
  change : clean (tree A.change.program) = true
  peek : clean (tree A.peek.program) = true

theorem Plain.unload (ha : Plain A) : clean (tree A.unload.program) = true :=
  ha.peek

theorem Plain.limit (ha : Plain A) (ht : t ≤ u) (hb : a ≤ b) :
    Plain (A.limit ht hb) :=
  ⟨ha.make,ha.change,ha.peek⟩

theorem leaf : Plain (Buffer.leaf (K:=K) (X:=X)) := ⟨rfl,rfl,rfl⟩

theorem combine (ha : Plain A) (hb : Plain B) :
    Plain (Buffer.combine A B) :=
  ⟨clean.pair (clean.seq rfl ha.make) (clean.seq rfl hb.make),
    clean.sum rfl (clean.pair (clean.seq rfl ha.change) rfl) (clean.pair rfl (clean.seq rfl hb.change)),
    clean.sum rfl (clean.seq rfl ha.peek) (clean.seq rfl hb.peek)⟩

theorem transport (hn : m=n) (ha : t=u)
    {e : Store K X m t a = Store K X n u a}
    {B : Store K X n u a} (h : Plain B) :
    Plain (e.mpr B) := by
  subst n u
  exact h

theorem balanced (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Plain (Buffer.balanced (K:=K) (X:=X) k hp hm) := by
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
      unfold Buffer.balanced
      simp only [Nat.recAux, dite_eq_right hn]
      apply transport hx (congrArg (fun w => 100*(k+1+1)*w) hx)
      exact p.limit _ _

end WLMI.ThreadBits.Scanning.Buffers
end
