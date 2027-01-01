import WLMI.ThreadBits.TotalTrees

/-! # Bisection and arbitrary partial-sum probes in the narrow support test -/
noncomputable section
namespace WLMI.ThreadBits.TotalTrees
open WLMI.History WLMI.Model WLMI.Ribbon
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d h l b a : ℕ} {T : Ribbon.Forest K n h} {x y : V} {v : Delay.Vec K d}
    {P : X → Fin n → Bool}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem search (L : Laws C) (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : ∀ z, C.safe b (tree p.program) (.prod x z)) (h : ℕ) (w : V) :
    C.safe b (tree (Bisect.searchCode (F:=P) p h).program) (.prod x w) := by
  induction h generalizing w with
  | zero => exact C.free rfl
  | succ h ih =>
    apply C.seq
    · apply C.pair (C.free rfl)
      apply C.branch
      · apply C.seq (C.free rfl)
        apply L.option
        · exact C.free rfl
        · exact fun _ => C.free rfl
        intro z _
        apply C.seq (C.free rfl)
        threadOut C
        exact hp z
      · exact C.free rfl
      · exact C.free rfl
    · erw [C.out_pair,C.out_fst]
      exact ih _

theorem bisect (L : Laws C) (p : Build K (fun z : X × Fin n => P z.1 z.2) a)
    (hp : ∀ z, C.safe b (tree p.program) (.prod x z)) (h : ℕ) :
    C.safe b (tree (Bisect.code (F:=P) p h).program) x := by
  apply C.seq (C.free rfl)
  threadOut C
  exact search L (P:=P) p hp (h+1) _

theorem Plain.digest (ht : Plain T) (l : ℕ)
    (hx : x.fst.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Ribbon.sumCode T (d:=d) (l:=l)).program) x := by
  apply C.sigma; intro i
  apply C.times
  · rfl
  · exact C.free (cat rfl ht.peek)
  · threadOut C
    change C.small _ (x.fst.snd.read i.val)
    rw [hx]
    exact Pending.read C hv i

theorem Plain.test (ht : Plain T) (l : ℕ)
    (hx : x.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) (z : V) :
    C.safe b (tree (Ribbon.testCode T (d:=d) (l:=l)).program) (.prod x z) := by
  apply C.branch
  · apply C.fold_all (C.free rfl)
    intro i u
    apply C.branch
    · apply C.seq
      · apply C.seq (C.free rfl)
        apply ht.digest l _ hv
        threadOut C
        exact hx
      · exact C.free rfl
    · exact C.free rfl
    · exact C.free rfl
  · exact C.free rfl
  · exact C.free rfl

theorem Plain.pick (ht : Plain T) (L : Laws C) (l : ℕ)
    (hx : x.snd.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Ribbon.pickCode T (d:=d) (l:=l)).program) x := by
  apply L.option
  · apply C.seq
    · apply C.seq (C.free rfl)
      erw [C.out_snd]
      exact bisect L (P:=fun z : Ribbon.Ask T d l => quiet T z.1 z.2)
        (Ribbon.testCode T) (ht.test (x:=x.snd) l hx hv) h
    · exact C.free rfl
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

end WLMI.ThreadBits.TotalTrees
end
