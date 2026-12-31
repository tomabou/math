import Rank2.UniformForest.Attend
import Rank2.UniformForest.Queries

/-! Direct exterior test in a tree using the primary panel followed by
its supplemental shelf. -/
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


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}


@[macro_inline] def coordinate (i : WithinLine B) : Line m := (i.1.val,i.2)

@[macro_inline] def residual (h : ∀ i j, EC (z₁ i j) c w)
    (x : ∀ i, EC (a₁ i ()) c k) (hc : k+w+8 ≤ c)
    (p i : Line m) (j : I) :
    EC (ratioCell a₁ z₁ p i j) c 0 :=
  ((x p).mul (h i j) (by omega)).sub ((x i).mul (h p j) (by omega)) (by omega)

@[macro_inline] def examine (v : Layout Y) (o : Ref Y)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : k+w+8 ≤ c) (u : I → Line m) (hu : ∀ i, u i = e i)
    (r : WithinLine (Y.forest.set o.idx) × I) :
    EC (lookout (Y.forest.set o.idx) (Y.forest.inPivot o.idx) e a₁ z₁ r) c 0 := by
  rw [lookout,←hu,←v.contains,←v.pivot_eq]
  split
  · exact EC.lit false (by omega)
  · exact residual h x hc (v.pivot o) (coordinate r.1) r.2

namespace Chart

@[macro_inline] def recordRay (v : Chart s c b) (o : Ref Y)
    (ho : Y.forest.selected o.idx) (hc : 2*b+528 ≤ c) (i k : Line m) :
    FF (s.recordRay ⟨o.idx,ho⟩ i k) c 21 := by
  rw [Sight.recordRay]
  change FF ((s.twice (Y.forest.inPivot o.idx) i k).bind _) _ _
  simp only [←v.layout.pivot_eq]
  refine (v.twice hc (v.layout.pivot o) i k).bind (b':=2) ?_
  intro y
  have he : v.layout.area o = Y.forest.set o.idx := funext (v.layout.contains o)
  rw [← he]
  exact FF'.label (view:=id) (some (Ray.mk (v.layout.pivot o) i false
    (Queue.outer false (v.layout.area o) y.memo)))

variable [Fintype I]

@[macro_inline] def ray (v : Chart s c b) (o : Ref Y) (ho : Y.forest.selected o.idx)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) (u : I → Line m) (hu : ∀ i, u i = e i)
    {t : Stream I} (ht : t.Sorted iOrder) :
    FF (s.searchRay ⟨o.idx,ho⟩ e iOrder a₁ z₁) c 24 := by
  unfold Sight.searchRay
  refine (Stream.grid (v.layout.lines_sorted o) ht (b:=0)
    (l:=lookout (Y.forest.set o.idx) (Y.forest.inPivot o.idx) e a₁ z₁)
    (examine v.layout o h x (by omega) u hu) (by omega)).play.bind (b':=21) ?_

  intro m₀
  refine FF'.byOption m₀ (fun hm => ?_) (fun r hm => ?_)
  · rw [hm]
    exact (FF'.label (view:=id) none).pad
  · rw [hm]
    simp only [id_eq,← hu]
    exact v.recordRay o ho (by omega) (coordinate r.1) (u r.2)

@[macro_inline] def inspect (v : Chart s c b) (o : Ref Y) (ho : Y.forest.selected o.idx)
    (a : Columns e) (r : Panel P c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (s.searchRay ⟨o.idx,ho⟩ (Sum.elim e P.column) (roll e P.order)
      a₁ (fun i => Sum.elim (z₁ i) (P.bank i))) c 24 :=
  v.ray o ho (z₁:=fun i => Sum.elim (z₁ i) (P.bank i))
    (fun i j => match j with
      | .inl j => h i j
      | .inr j => r.read i j)
    x hc (Sum.elim a.value r.value) (by
      rintro (i|j)
      · exact a.correct i
      · exact r.correct j)
    (a.order.merge r.order)

end Chart
end Queue
end Rank2.UniformForest
