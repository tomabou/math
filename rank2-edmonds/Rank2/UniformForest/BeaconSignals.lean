import Rank2.UniformForest.BeaconIndex
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Forest.GroupWrite Forest.Retry Forest.Secant UniformDense
open scoped Classical

namespace Beacon
variable {H : Type} [Fintype H] {D : Deck m H} {D₀ : Deck m Y.nodes}
    {x : A K} {h : K → ℕ}


structure Signals (D : Deck m Y.nodes) where
  data : Index m
  loyal : Coherent D D.index data

@[macro_inline] def dispatch (v : Travel.Deck Y D₀) (A : Wire) (c : ℕ) (hc : 1 ≤ c) :
    Marks D₀.dispatch (fun _ : Signals D₀ => D₀.book) c (6*m+6) (A:=A) where
  run _ _ :=
    let r := load v.extra
    ⟨⟨r.val,(found v).val⟩,r.work,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hv := found v
    obtain ⟨w,hw,ht⟩ := exactTrace h x D₀
    refine ⟨w,?_,?_⟩
    · simpa only [Nat.eq_zero_of_le_zero hv.peak] using hw
    have hh := ht.trans (Nat.le_mul_of_pos_left w hc)
    have hu := Nat.mul_le_mul_left (c*w+(6*m+6)) (rate_large (N+w))
    exact hv.work.trans ((by omega : _ ≤ (c*w+(6*m+6))*16384).trans hu)
  same _ _ _ := ⟨rfl,rfl⟩

variable (v : Signals D₀)

theorem ready (i : Y.nodes) (hi : i ∈ D₀.records) :
    v.data.get (atRoot Y i) = some (Deck.lookup D₀.book i hi) := by
  rw [v.loyal,←Option.some_get (D₀.addressed i hi)]
  rfl

theorem quiet (i : Y.nodes) (hi : i ∉ D₀.records) :
    v.data.get (atRoot Y i) = none := by
  rw [v.loyal]
  cases e : D₀.index i with
  | none => rfl
  | some k =>
    exfalso
    have h := D₀.stored i
    rw [e] at h
    exact hi (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨D₀.extra.get k,List.get_mem _ _,h.1⟩))

end Beacon
end Rank2.UniformForest.Interior
