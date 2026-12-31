import Rank2.UniformForest.Guide
import Rank2.UniformForest.Members

/-! Issue the saved discrepancy test at each physical root. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}



variable {s : Saved m p} {d : Slots.Book m m} {a : Notes m p}


def path (hg : s.Grouped d) (v : Fin m) : Road m := ⟨m,d,v,hg.valid⟩

@[macro_inline] def select (t : Reader q c b) (h : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) (hg : s.Grouped d)
    (a : Notes m p) (v : Fin m) :=
  Mission.run (sample t h hc (s.part v)) ha (Mission.build s.data (path hg v) (a.get v))

@[macro_inline] def pattern (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) (hg : s.Grouped d)
    (a : Notes m p) : Marks.Pattern A m (Reply m p) where
  step h y v :=
    if s.root v then
      let z := (select t f hc ha hg a v).run h y
      ⟨z.val,z.work+512,z.peak⟩
    else .step none 48
  same := by
    intro K _ _ h g y v
    split
    · have ht := (select t f hc ha hg a v).same h g y
      exact ⟨ht.1,congrArg (·+512) ht.2⟩
    exact ⟨rfl,rfl⟩

theorem serves (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) (hg : s.Grouped d)
    (he : Coded s.model.stamp a) :
    (pattern t f hc ha hg a).Serves (Reader.positions s.model)
      (fun i => (s.model.stamp i).lead (s.model.forest.tree i)
        (Memory.sample q u (s.model.forest.set i))) c 7 := by
  intro K _ _ N h x y hx
  constructor
  · intro i
    have hr : s.root (atRoot s.model i) = true := (s.root_iff _).mpr ⟨i,rfl⟩
    have hp := Mission.exact (D:=s.data) (r:=path hg (atRoot s.model i))
      (T:=s.model.forest.tree i) (hg.indices i)
      (fun v hv => (s.parent_eq v).trans (s.model.cover.parent_on i v hv)) (he i)
      (Memory.sample q u (s.part (atRoot s.model i)))
    have hj := (select t f hc ha hg a (atRoot s.model i)).ok h hx
    dsimp only
    rw [← show Memory.sample q u (s.part (atRoot s.model i)) = Memory.sample q u (s.model.forest.set i) from congrArg (Memory.sample q u) (funext (s.part_eq i))]
    simp only [pattern,Reader.positions,Function.Embedding.coeFn_mk,hr,ite_true,← hp]
    obtain ⟨w,hw,hw'⟩ := hj
    exact ⟨w,hw,hw'.charge (by decide)⟩

  intro v hv
  have he : ¬ s.root v = true := fun h => hv ((s.root_iff v).mp h)
  simp only [pattern,he,Bool.false_eq_true,ite_false]
  exact ⟨show 48 ≤ 1024 by decide,rfl⟩

@[macro_inline] def survey (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) (hg : s.Grouped d)
    (he : Coded s.model.stamp a) :
    Marks (s.model.guides q u) (fun v : Vector (Reply m p) m => fun i =>
      v.get (atRoot s.model i)) c (m*8+1) :=
  (pattern t f hc ha hg a).sweep (serves t f hc ha hg he)

end Queue
end Rank2.UniformForest
