import WLMI.ThreadBits.SketchBalanced
import WLMI.Arrays.Buffer

/-! # Plain balanced buffers incur no priced scalar operation -/
noncomputable section
namespace WLMI.ThreadBits.Buffers
open WLMI.Buffer WLMI.Model
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K]
    {k l n m a b t u : ℕ} {A : Store K X m t a} {B : Store K X n u b}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Plain (A : Store K X m t a) : Prop where
  make : plain (tree A.make.program) = true
  change : plain (tree A.change.program) = true
  peek : plain (tree A.peek.program) = true

theorem Plain.unload (ha : Plain A) : plain (tree A.unload.program) = true :=
  ha.peek

theorem Plain.limit (ha : Plain A) (ht : t ≤ u) (hb : a ≤ b) :
    Plain (A.limit ht hb) :=
  ⟨ha.make,ha.change,ha.peek⟩

theorem leaf : Plain (Buffer.leaf (K:=K) (X:=X)) := ⟨rfl,rfl,rfl⟩

theorem combine (ha : Plain A) (hb : Plain B) :
    Plain (Buffer.combine A B) :=
  ⟨fork (cat rfl ha.make) (cat rfl hb.make),
    Trees.plain_sum rfl (fork (cat rfl ha.change) rfl) (fork rfl (cat rfl hb.change)),
    Trees.plain_sum rfl (cat rfl ha.peek) (cat rfl hb.peek)⟩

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

end WLMI.ThreadBits.Buffers
end
