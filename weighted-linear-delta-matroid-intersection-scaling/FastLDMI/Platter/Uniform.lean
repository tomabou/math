import FastLDMI.Platter.Verified

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Arbor Scaling Tier.Emit
noncomputable section
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N M i m u c : ℕ} {ε C : ℝ}
    {p : MM.Bank} {h : Compressed.Catalog} {γ f t : ℕ → ℕ} {data : Label m i}

def price (q : Arithmetic ε) (C : ℝ) (useTies : Bool) (γ f t : ℕ → ℕ) (N : ℕ) :=
  rate (γ N) (5000+factor (f N) (γ N) N q+1154*t N)
    (Blocking.Tree.fee C ε (pad useTies N*N)) (pad useTies N)

theorem base_ok (a : Series γ 0) : Series (fun N => base (γ N)) 0 :=
  (a.factor 200).initial 100000

theorem factor_ok (q : Arithmetic ε) (a : Series γ 0) (b : Series f ε) :
    Series (fun N => factor (f N) (γ N) N q) ε := by
  have v := ((a.constant 1).factor 600).right (Series.logLimit.constant 2)
  exact (((Grid.invert_ok q).initial 400).together (b.factor 2)).together
    (v.extend q.valid.positive.le)

theorem curve_ok (j : 0 < C) (l : 0 < ε) :
    Series (fun N => Blocking.Tree.fee C ε (4*N)) ε := by
  have w := Series.ceiling (mul_nonneg j.le
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) ε)) l.le
  apply w.mono
  intro n _
  unfold Blocking.Tree.fee
  push_cast
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg _),mul_assoc]

theorem price_ok (q : Arithmetic ε) (j : 0 < C)
    (a : Series γ 0) (b : Series f ε) (v : Series t ε) :
    Series (price q C true γ f t) ε := by
  have s := (((factor_ok q a b).initial 5000).together (v.factor 1154)).factor 2
  have l := q.valid.positive
  have e := (((curve_ok j l).factor 2).right (Series.fixed (4^2)))
  exact (((base_ok a).extend l.le).together s).together e

theorem coeff_le (d : Plan ε (Axes (Term m i) (Fin i)) K)
    (γ f t : ℕ → ℕ) (c : ℕ) (C : ℝ) :
    coeff d (γ d.N) (f d.N) (t d.N) c C ≤ price d.q C d.ties γ f t d.N * discount d.N c := by
  unfold coeff Plan.bill price dim rate
  rw [add_mul (base _ + _),add_mul (base _)]
  have a (x : ℕ) : x ≤ x*discount d.N c := Nat.le_mul_of_pos_right _ (discount_pos ..)
  apply Nat.add_le_add _ (a _)
  exact Nat.add_le_add (a _) (le_of_eq (by ring))

theorem supply_one (q : Arithmetic ε) (u₀ : Compressed.Uniform h C ε)
    (geo : Geometry m i N u data) (prod : Grid.Program p N (f N))
    (γ : ℕ → ℕ) (useTies : Bool) {desk : Desk (Global.Point m i) K}
    (a : Handles desk useTies N (t N) c) :
    Plate.Available K m i data N (γ N) (price q C useTies γ f t N * discount N c) := by
  let d : Plan ε (Global.Point m i) K := ⟨Global.both m i,N,useTies,desk,q,p⟩
  have pos : 0 < data.M := by have := geo.size.high;omega
  have v : Room d (ordinal _) (ordinal i) data.M :=
    ⟨geo.size.cover,geo.size.height,pos,geo.room_axis,
      (ordinal_len _).le.trans geo.terms,(ordinal_len _).le.trans geo.pairs⟩
  have b : Design d data.M (f N) (t N) c := ⟨v.budget,pos,v.space,prod,a⟩
  exact ⟨_,_,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (coeff_le d γ f t c C)),
    verified u₀ v b _⟩

end
end FastLDMI.Platter
