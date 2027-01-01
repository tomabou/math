import WLMI.BodyHeight.Factors
import WLMI.Weights.ChainCost
import WLMI.Weights.Policy
import WLMI.Weights.ForestFit

/-! # Certificates for the generated price and forest builders -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model Model.Build
variable {n u d m t : ℕ} {w : Fin n → ℚ} {K X : Type} [Field K] [DecidableEq K]

theorem power_factor (k : ℕ) :
    Factor w u 1 (tree (Flag.powerOfTwo (K:=K) (X:=X) k).program) := by
  rw [pow_tree]
  exact Factor.power k

theorem count_factor (k : ℕ) :
    Factor w u 1 (tree (Ball.indexCost (K:=K) (X:=X) k).program) := by
  rw [count_tree]
  exact Factor.count k

theorem natural_factor (k : ℕ) (hk : k ≤ u) :
    Factor w u 0 (tree (natural (K:=K) (X:=X) k).program) := by
  rw [nat_tree]
  exact Factor.literal k hk

theorem scaled_product {f : X → ℝ} (p : Build K f t) (k : ℕ)
    (h : Tame w u 1 (tree p.program)) :
    Tame w u 1 (tree (rt (Flag.powerOfTwo k) p).program) :=
  (power_factor (K:=K) (X:=X) k).knownL h (.inl rfl)

theorem lower_scale {f : X → ℝ} (p : Build K f t) (k : ℕ)
    (h : Tame w u 2 (tree p.program)) :
    Tame w u 2 (tree (Flag.lowerCode k p).program) :=
  (power_factor (K:=K) (X:=X) k).divide h

theorem lift_price (k : ℕ) :
    Tame w u 1 (tree (Flag.liftPriceCode (K:=K) k).program) :=
  scaled_product (atom (.copy (X:=ℝ)) (K:=K)) k (Tame.of_atoms (fun _ _ => trivial))

theorem one : Factor w u d (.atom .one) :=
  ⟨Tame.of_atoms (fun _ _ => trivial),fun _ _ _ => .real (Level.seed .one)⟩

theorem large_factor (i j : ℕ) :
    Factor w u 4 (tree (Ball.largeCode (K:=K) (X:=X) i j).program) := by
  have h := ((count_factor (K:=K) (X:=X) (w:=w) (u:=u) i).pair
    (count_factor (K:=K) (X:=X) j)).step .add
  have g := (h.pair one).step .add
  exact (((count_factor (K:=K) (X:=X) 4).mono (by decide : 1 ≤ 3)).pair g).step .rtimes

theorem forest_radius (i k : ℕ) :
    Tame w u 3 (tree (Ball.radiusCode (K:=K) (n:=i) k).program) := by
  have h := ((count_factor (K:=K) (X:=Wt i) (w:=w) (u:=u) 96).pair
    (count_factor (K:=K) (X:=Wt i) k)).step .rtimes
  have hl : Tame w u 3 (tree (Ball.loadCode (K:=K) (n:=i)).program) := by
    apply Tame.of_atoms
    repeat' first | constructor | exact fun _ _ => trivial
  exact h.divide hl

end WLMI.BodyHeight
