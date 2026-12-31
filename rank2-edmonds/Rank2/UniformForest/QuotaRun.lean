import Rank2.UniformForest.Eligible
import Rank2.UniformForest.PhysicalCost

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

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}


structure Quotas (Y : Memory m p) (r : Routes Y) where
  rows : Vector (Capped.Bits m) m
  test : ∀ i j : Y.nodes,
    (rows.get (atRoot Y i)).get (atRoot Y j) = true ↔ j ∈ r i

noncomputable abbrev counts (u : Positions Y) := Archive.quota (positions u)

theorem short (u : Positions Y) :
    Fintype.card (Σ i, ↥(counts u i)) ≤ m := by
  simp only [Fintype.card_sigma,Fintype.card_coe,counts,Archive.quota_size]
  refine (Finset.sum_le_sum fun i _ => min_le_left _ _).trans ?_
  exact total_count_le _ Y.cover.apart

open UniformDense
@[macro_inline] def calculate (l : Layout Y) (u : Positions Y) :
    Run (Quotas Y (counts u)) :=
  let rowCost := fun i =>
    let t := decisions l u i
    Run.mk t.val (t.work+64) t.peak
  let t := fill rowCost
  ⟨⟨t.val, by
    intro i j
    dsimp only [t]
    rw [Measure.value]
    exact admits_iff l u i j⟩,t.work,t.peak⟩

abbrev capFee (m : ℕ) := fillW m (Capped.Cost m m+64)

theorem calculated (l : Layout Y) (u : Positions Y) :
    Post (calculate l u) (capFee m) 0 (fun _ => True) := by
  have hp := fill_ok (f:=fun i =>
      let t := decisions l u i
      Run.mk t.val (t.work+64) t.peak)

    (w:=Capped.Cost m m+64) (b:=0) (P:=fun _ _ => True) (fun i => by
      have h := (Capped.scan (eligible l u i)).ok (l.grouped.count i)
      rw [List.length_finRange] at h
      exact ⟨trivial,Nat.add_le_add_right h.work 64,h.peak⟩)
  exact ⟨trivial,hp.work,hp.peak⟩

/-- Reserve the product dictionary on the ambient lines once per
construction. Even on the empty graph this covers the guard and the
empty dictionary, in addition to the measured quota scans. -/
theorem accounted (l : Layout Y) (u : Positions Y) (N c w : ℕ) :
    Credit N c (capFee m) w ((calculate l u).work+PhysicalCost.cost m) := by
  have hp : m+1 ≤ capFee m := by
    unfold capFee fillW
    rw [Nat.mul_add]
    omega
  have hh : PhysicalCost.cost m ≤ 84*capFee m := by
    unfold PhysicalCost.cost
    omega
  have ht := (calculated l u).work
  refine le_trans (b:=capFee m*85) (by omega) ?_
  exact Nat.mul_le_mul (Nat.le_add_left ..) ((show 85 ≤ 16384 by decide).trans (rate_large _))

@[macro_inline] def admit (l : Layout Y) (u : Positions Y) :
    Marks (Archive.retainCounted (A:=A) (positions u))
      (fun _ : Quotas Y (counts u) => counts u) c (capFee m) where
  run _ _ :=
    let t := calculate l u
    ⟨t.val,t.work+PhysicalCost.cost m,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hv := calculated l u
    obtain ⟨w,hw⟩ := retain h x (positions u)
    refine ⟨w,?_,?_⟩
    · simpa only [Nat.eq_zero_of_le_zero hv.peak] using hw
    · exact accounted l u N c w
  same _ _ _ := ⟨rfl,rfl⟩

end Ports
end Queue
end Rank2.UniformForest
