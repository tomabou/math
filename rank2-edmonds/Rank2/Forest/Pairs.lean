import Rank2.Forest.Pack

/-! A callable pair merge for arbitrary sparse predicates at the two
endpoints, with the size of every chart and the extraction cost charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge Code Run Polynomial

variable {α β K : Type} [Field K] [DecidableEq K] {d s u h c v b w t : ℕ} {g : Gauge K}
    {A : Wire} {x : A K} {F : Family α s K} {F' : Family β s K}
    {l : List (Test α)} {r : List (Test β)} {q : Access A α s} {q' : Access A β s}
    {p : Merge.Pair d s 2 u 3} {P : ℕ[X]} {z : Fin d → K} {a : Code A (Point d)}

def combine (a : Code A (Point d)) (p : Merge.Pair d s 2 u 3)
    (q : Access A α s) (l : List (Test α)) (q' : Access A β s) (r : List (Test β)) :=
  Code.seq (.pair a (.pair (q.pack l u) (q'.pack r u))) p

def Outcome (z : Fin d → K) (F : Family α s K) (l : List (Test α))
    (F' : Family β s K) (r : List (Test β)) (y : Fin s → K) :=
  (∀ i, y i ∈ Set.range z) ∧ F.Holds l y ∧ F'.Holds r y

theorem combine_runs (hp : Merges p t P) (ha : Meets (a.run (height g) x) z v b)
    (hz : Stage.Alphabet g c z) (hh : 7 ≤ h) (hs : s ≤ u)
    (hq : Ready g q x F w h) (hq' : Ready g q' x F' w h)
    (hl : weight l ≤ u) (hr : weight r ≤ u)
    (he : Clear F.base l) (he' : Clear F'.base r) :
    Runs g (combine a p q l q' r) x (Outcome z F l F' r)
      (v+2*Access.work s u w+t) (b+h+P.eval (c+h+s+u)) := by
  obtain ⟨hj,hj'⟩ := Access.pack_ok hq hh hl he hs
  obtain ⟨hk,hk'⟩ := Access.pack_ok hq' hh hr he' hs
  obtain ⟨y,hy,hgrid,hgood,hgood'⟩ := hp K g c h z _ _ hz hj' hk'
  have hx := seq_meets (pair_meets ha (pair_meets hj hk)) hy
  exact ⟨y,hx.weaken (by omega) (by omega),hgrid,
    (Family.chart_holds hl).mp hgood,(Family.chart_holds hr).mp hgood'⟩

theorem Outcome.bounded {y : Fin s → K} (h : Outcome z F l F' r y)
    (hz : Stage.Alphabet g c z) : Stage.Bounded g c y := by
  intro i
  obtain ⟨j,hj⟩ := h.1 i
  rw [← hj]
  exact hz.2 _

end Rank2.Forest.Circuit
