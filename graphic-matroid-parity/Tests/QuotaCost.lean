import Tests.Quota
import Tests.NearCalls
import GMP

/-!
# Fixed-record overhead with four full tables at length five

The six table terms are bills of the original backend, before the cap
adapter. The two probes and the terminal miss are also kept as actual
call costs. The constant covers every other operation of the reduced
driver apart from the greedy call.
-/

namespace GMP.QuotaCost

open GMP.Outer GMP.NearCapacity GMP.Cost

/-- Correcting the cap takes eight operations and linking the table takes one. -/
private theorem adapted (p : Backend) (s : Board) (hs : s.1.1 = 31)
    {ℓ : ℕ} (lo : 3 ≤ ℓ) (hi : ℓ ≤ 5) :
    let z := p.table.run (Capped.params 31 ℓ,s)
    (Capped.wrap p).table.run (params 31 ℓ,s) = (z.1,z.2+9) := by
  have cfg := (configure_spec (by decide : 0 < 31) (show 0 < ℓ by omega)).1
  have ticks : (Capped.choose (params 31 ℓ,s)).2 = 8 := by
    rw [← cfg,Quota.configure_at lo hi]
    simp only [Capped.choose,hs,branch,Cost.bind,Cost.mul,Cost.div,Cost.eq,ret,
      Cost.le,decide_true,ite_true]
    split <;> rfl
  have sel : Capped.choose (params 31 ℓ,s) = (Capped.limit 31 ℓ,8) :=
    Prod.ext (Capped.choose_spec 31 ℓ s hs).1 ticks
  have same : Capped.adjust ((params 31 ℓ,s),Capped.limit 31 ℓ) =
      (Capped.params 31 ℓ,s) := rfl
  simp only [Capped.wrap,Capped.table,Cost.bind,sel,same]
  exact Prod.ext rfl (by dsimp only; omega)

/-- Use the actual four consecutive table results to form the loop history. -/
private theorem five (p : Backend) (s u₁ u₂ u₃ u : Board)
    (hs : s.1.1 = 31) (h₁ : u₁.1.1 = 31) (h₂ : u₂.1.1 = 31)
    (h₃ : u₃.1.1 = 31) (hu : u.1.1 = 31)
    (e₁ : (p.table.run (Capped.params 31 5,s)).1 = (u₁,true))
    (e₂ : (p.table.run (Capped.params 31 5,u₁)).1 = (u₂,true))
    (e₃ : (p.table.run (Capped.params 31 5,u₂)).1 = (u₃,true))
    (e₄ : (p.table.run (Capped.params 31 5,u₃)).1 = (u,true))
    (last : (p.table.run (Capped.params 31 5,u)).1 = (u,false))
    (probe : (p.probe.run (5,u)).1 = (u,false)) :
    let a := params 31 5
    let g := fun b => ((Capped.wrap p).table.run (a,b)).2
    Series (Capped.wrap p) a s u [g s,g u₁,g u₂,g u₃] := by
  have same (b : Board) (h : b.1.1 = 31) := (Capped.table_spec p 31 5 b h).1
  exact .full ((same s hs).trans e₁) (.full ((same u₁ h₁).trans e₂)
    (.full ((same u₂ h₂).trans e₃) (.full ((same u₃ h₃).trans e₄)
      (.done ((same u hu).trans last) probe))))

def fee (p : Backend) (x : GMP.Input) (s u₁ u₂ u₃ u : Board) : ℕ :=
  (Greedy.routine.run x).2 +
  (p.table.run (Capped.params 31 3,s)).2 + (p.probe.run (3,s)).2 +
  (p.table.run (Capped.params 31 5,s)).2 + (p.table.run (Capped.params 31 5,u₁)).2 +
  (p.table.run (Capped.params 31 5,u₂)).2 + (p.table.run (Capped.params 31 5,u₃)).2 +
  (p.table.run (Capped.params 31 5,u)).2 + (p.probe.run (5,u)).2 +
  (p.next.run u).2 + 1228

/-- The first phase exhausts its table. The second reaches its cap four
times, then exhausts its fifth table. Each exhausted table has a failed
probe, and the terminal call stops on its first iteration. -/
theorem bill (p : Backend) (x : GMP.Input) (s u₁ u₂ u₃ u : Board)
    (seed : (Greedy.routine.run x).1 = s)
    (hs : s.1.1 = 31) (h₁ : u₁.1.1 = 31) (h₂ : u₂.1.1 = 31)
    (h₃ : u₃.1.1 = 31) (hu : u.1.1 = 31)
    (zero : Series (Capped.wrap p) (params 31 (Driver.dist 1)) s s [])
    (e₁ : (p.table.run (Capped.params 31 5,s)).1 = (u₁,true))
    (e₂ : (p.table.run (Capped.params 31 5,u₁)).1 = (u₂,true))
    (e₃ : (p.table.run (Capped.params 31 5,u₂)).1 = (u₃,true))
    (e₄ : (p.table.run (Capped.params 31 5,u₃)).1 = (u,true))
    (last : (p.table.run (Capped.params 31 5,u)).1 = (u,false))
    (probe : (p.probe.run (5,u)).1 = (u,false))
    (stop : (p.next.run u).1 = (u,true)) :
    reduceRun (Capped.wrap p) x = (u.2,fee p x s u₁ u₂ u₃ u) := by
  have seq := five p s u₁ u₂ u₃ u hs h₁ h₂ h₃ hu e₁ e₂ e₃ e₄ last probe
  have a := Series.phase (i := 0) (by decide : 0 < 31) hs zero (by decide)
  have b := Series.phase (i := 1) (by decide : 0 < 31) hs seq (show 4 < 31/2+1 by decide)
  have term : terminal (Capped.wrap p) u = (u,(p.next.run u).2 + 6) := by
    have h : (Capped.wrap p).next = p.next := rfl
    simp only [terminal,Cost.bind,hu,Quota.layers.2.2.2,repeatUntil,untilFrom,h,
      stop,ite_true,Prod.mk.injEq,true_and]
    omega
  have L := Quota.layers.1
  have short_eq := Quota.configure_at (ℓ := 3) le_rfl (by decide)
  have d₁ : Driver.dist 1 = 3 := rfl
  have d₂ : Driver.dist 2 = 5 := rfl
  have same : (Capped.wrap p).probe = p.probe := rfl
  simp only [reduceRun,short,Cost.bind,seed,hs,L,loop,loopFrom,a,b,term,
    Series.bill,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    show 0+1 = 1 from rfl,show 1+1 = 2 from rfl,d₁,d₂,short_eq,Quota.configured,
    adapted p s hs (ℓ := 3) le_rfl (by decide),
    adapted p s hs (ℓ := 5) (by decide) le_rfl,
    adapted p u₁ h₁ (ℓ := 5) (by decide) le_rfl,
    adapted p u₂ h₂ (ℓ := 5) (by decide) le_rfl,
    adapted p u₃ h₃ (ℓ := 5) (by decide) le_rfl,
    adapted p u hu (ℓ := 5) (by decide) le_rfl,
    show (params 31 3).1 = 3 from rfl,show (params 31 5).1 = 5 from rfl,
    same,ret,fee,Prod.mk.injEq,true_and]
  omega

end GMP.QuotaCost
