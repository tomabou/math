import Rank2.UniformForest.Measure
import Rank2.UniformForest.Gather
import Rank2.UniformForest.Retain

/-! Labels that never fail and preserve the input file. These can
be replayed in any order, including in a sweep through a superset
with a cheap default at unused addresses. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

def Names (N c b : ℕ) (h : K → ℕ) (f : Select A I) (x : A K)
    (i : I) (r : Run α) :=
  ∃ w, Trace h f x w r.peak (.send i x) ∧ Credit N c b w r.work

structure Marks (f : Select A I) (view : α → I) (c b : ℕ) where
  run : ∀ {K : Type} [Field K] [DecidableEq K],
    (K → ℕ) → Storage A K → Run α
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : A K} {y : Storage A K}, Rep N A y x →
      Names N c b h f x (view (run h y).val) (run h y)
  same : ∀ {K : Type} [Field K] [DecidableEq K]
    (h g : K → ℕ) (x : Storage A K), Online.Same (run h x) (run g x)

namespace Names

theorem label (i : I) (hx : v.work ≤ 16384) (hh : v.peak = 0)
    (hb : 1 ≤ b) : Names N c b h (Flow.label i) x i v := by
  exact ⟨0,hh.symm ▸ Trace.label h x i,(Credit.sm N c hx).mono le_rfl hb⟩

theorem bind {g : I → Select A J} {j : J} {t : Run β} {b' : ℕ}
    (hf : Names N c b h f x i v) (hg : Names N c b' h (g i) x j t)
    (out : Run α) (ho : out.work ≤ v.work+t.work+16)
    (hp : out.peak = max v.peak t.peak) :
    Names N c (b+b'+1) h (f.bind g) x j out := by
  obtain ⟨w,h₁,hw⟩ := hf
  obtain ⟨n,h₂,hn⟩ := hg
  refine ⟨w+n,?_,?_⟩
  · rw [hp]
    exact h₁.bind h₂
  · exact ho.trans ((hw.plus hn).charge (show 16 ≤ 16384 by decide))

theorem branch {p : Code A Flag} {l r : I}
    {v : Run Bool} {b' : ℕ} (hp : Sim N c b' Flag v (p.run h x))
    (hc : b'+1 ≤ c) :
    Names N c 0 h (Flow.branch p (Flow.label l) (Flow.label r)) x
      (if v.val then l else r)
      (Run.mk v.val (v.work+8) v.peak) := by
  refine ⟨(p.run h x).work+1,?_,(hp.paid.charge
    (show 8 ≤ 16384 by decide)).cost (Nat.zero_lt_succ _) hc⟩
  have he : Trace h (if (p.run h x).val then Flow.label l else Flow.label r) x
      0 0 (.send (if v.val then l else r) x) := by
    rw [hp.rep.addr]
    cases (p.run h x).val <;> exact Trace.label h x _
  simpa only [hp.peak,Nat.max_zero,Nat.add_zero] using Trace.branch p he

end Names

namespace Marks

@[macro_inline] def play (e : Marks f view c b) : FF' f view c (b+1) where
  run h x :=
    let t := e.run h x
    ⟨some ⟨t.val,x⟩,t.work+12,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨w,ht,hw⟩ := e.ok h hx
    exact .send rfl ht (hx.mono (Nat.le_add_right ..))
      (hw.charge (show 12 ≤ 16384 by decide))
  same := by
    intro K _ _ h g x
    have hs := e.same h g x
    refine ⟨?_,congrArg (·+12) hs.2⟩
    simp only [hs.1]

end Marks

end Rank2.UniformForest
