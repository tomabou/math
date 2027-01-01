import FastLDMI.Coast.Full
import FastLDMI.Arms.TJ.Many

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}
open Star
namespace Tail
variable (w : Tail h q B p H s)
include w


variable {D : Finset V} {m : V → V} {l : List V}

theorem paired (e : i ∈ s) : ∃ j ∈ s, j ≠ i ∧ q j = q i := by
  obtain ⟨j,y,n⟩ := w.other.paired i e
  exact ⟨_,w.calm_side.whole _ e _ y,n,(w.other.fiber _ e _).mp y⟩

theorem open_row (e : i ∈ s) (v : ∀ j ∈ H, B i j = 0) : ∃ j ∈ s, B i j ≠ 0 := by
  by_contra! y
  obtain ⟨j,t,z,a⟩ := w.paired e
  suffices n : ∀ k ∈ H, k ≠ p → ¬hit q B s (B k) (unitVec K j) by
    simpa using w.full _ n _ t
  intro k u _
  rintro ⟨d,m,g,r⟩
  have l : j ∈ d := by
    by_contra z₁
    have b : Arms.hit q B d (B k) (unitVec K j) := ⟨_,Subset.rfl,g,r⟩
    exact (hit.flip b).nonzero fun x p => unit_supp j (mem_singleton_self _) x
      (fun k => z₁ ((mem_singleton.mp k) ▸ p))
  have c := g _ l i a.symm
  have r₀ : Null B d (unitVec K i) := by
    refine ⟨unit_supp _ c,fun x b => ?_⟩
    change B x ⬝ᵥ unitVec K i = _
    rw [dot_unit,w.calm.alt.skew,y _ (m b),neg_zero]
  have b := tested r _ r₀ (by rw [dot_unit,w.calm.alt.skew,v _ u,neg_zero]) (by simp [z])
  simpa using congrFun b i

theorem input (u : TJ.Sparse h B (H ∪ s) D m)
    (j : ∀ i ∈ s, i ∈ D → m i ∉ H) (a : l.Nodup)
    (b : ∀ i, i ∈ l ↔ i ∈ H ∧ i ≠ p) :
    TJ.Many.Input q B s D m l B := by
  have z (i) (n : i ∈ s) (v : i ∈ D) (k) (e : k ∈ H) : B i k = 0 := by
    by_contra y
    exact j _ n v ((u.row _ (mem_union_right _ n) v _ (mem_union_left _ e) y) ▸ e)
  refine ⟨w.clean,⟨?_,?_,?_⟩,?_,a,?_,?_⟩
  · intro i n v k t g d
    exact u.pair _ (mem_union_right _ n) v _ (mem_union_right _ t) g
      ((w.other.fiber _ n k).mpr d)
  · exact fun i n v k t => u.row _ (mem_union_right _ n) v _ (mem_union_right _ t)
  · exact fun i n v k t => u.apart _ (mem_union_right _ n) v _ (mem_union_right _ t)
  · intro i n v
    obtain ⟨k,t,e⟩ := w.open_row n (z _ n v)
    exact u.row _ (mem_union_right _ n) v _ (mem_union_right _ t) e ▸ t
  · intro i n k t
    obtain ⟨y,g,_⟩ := mem_filter.mp t
    rw [w.calm.alt.skew,z _ y g _ ((b i).mp n).1,neg_zero]
  exact fun r e => w.full r fun _ n k => e _ ((b _).mpr ⟨n,k⟩)


end Tail
end
end FastLDMI.Coast
