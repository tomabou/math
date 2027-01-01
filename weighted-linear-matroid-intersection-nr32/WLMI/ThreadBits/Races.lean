import WLMI.ThreadBits.SpineQueries

/-! # Plain balanced minimum trees incur no priced scalar operation -/
noncomputable section
namespace WLMI.ThreadBits.Races
open WLMI.Fast WLMI.Model
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K]
    {k l n m a b t u : ℕ} {A : TreeCost K X m t a} {B : TreeCost K X n u b}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Plain (A : TreeCost K X m t a) : Prop where
  make : plain (tree A.make.program) = true
  change : plain (tree A.change.program) = true
  best : plain (tree A.best.program) = true

theorem Plain.limit (ha : Plain A) (ht : t ≤ u) (hb : a ≤ b) :
    Plain (A.limit ht hb) :=
  ⟨ha.make,ha.change,ha.best⟩

theorem leaf : Plain (Fast.singleton (K:=K) (X:=X)) := ⟨rfl,rfl,rfl⟩

theorem combine (ha : Plain A) (hb : Plain B) :
    Plain (Fast.combine A B) := by
  have hn : plain (tree (nodeCode A B).program) = true :=
    fork (cat (fork (cat rfl ha.best) (cat rfl hb.best)) rfl) rfl
  exact ⟨cat (fork (cat rfl ha.make) (cat rfl hb.make)) hn,
    Trees.plain_sum rfl (cat (fork (cat rfl ha.change) rfl) hn)
      (cat (fork rfl (cat rfl hb.change)) hn),
    rfl⟩

theorem transport (hn : m=n) (ha : t=u)
    {e : TreeCost K X m t a = TreeCost K X n u a}
    {B : TreeCost K X n u a} (h : Plain B) :
    Plain (e.mpr B) := by
  subst n u
  exact h

theorem balanced (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Plain (Fast.selector (K:=K) (X:=X) k hp hm) := by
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
      unfold Fast.selector
      simp only [Nat.recAux, dite_eq_right hn]
      apply transport hx (congrArg (fun w => 200*(k+1+1)*w) hx)
      exact p.limit _ _

end WLMI.ThreadBits.Races

namespace WLMI.ThreadBits.SpineChecks
variable {K : Type} [Field K] [DecidableEq K] {n h : ℕ}

structure Sound (J : Spine.Kit K n h) : Prop where
  row : Buffers.Plain J.row
  col : Buffers.Plain J.col
  race : Races.Plain J.race
  forest : TotalTrees.Plain J.forest

theorem sound (hn : 0 < n) (hh : n+n ≤ 2^h) :
    Sound (Spine.kit (K:=K) hn hh) :=
  ⟨Buffers.balanced _ _ _,Buffers.balanced _ _ _,Races.balanced _ _ _,TotalTrees.balanced _ _ _⟩

end WLMI.ThreadBits.SpineChecks
end
