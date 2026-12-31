import Rank2.Internal.HitMask
import Rank2.Probe.Load

/-! Computational irrelevance outside the restricted slots. The two
readers are literally the same code when their masks agree on the
occupied coordinates of the restriction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens.Mask
open Large Large.Flow Layout Layout.Seat Finset
open Internal (Cost)
variable {m q d h k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {R : Route m} {s : Layout m q} {g : Gauge K} {e i j : Line m}
  {W : Wire} {V : Wire} {x : W K} {p : Code W (Flat.Weights m)}


theorem col (s : Layout m q) (R : Route m) (e : Line m) (p : Code W (Flat.Weights m)) :
    singleCol s (bits s R e) p = singleCol s (rule R e) p := by
  unfold singleCol
  congr 1
  funext i j
  cases hs : s.slot i.1 with
  | none => rfl
  | some u => simp only [bits_eq i.2 hs]

theorem row_eq (s : Layout m q) (R : Route m) (e : Line m) (p : Code W (Flat.Weights m)) :
    row s (bits s R e) p = row s (rule R e) p := by
  unfold row
  congr 1
  funext i j
  cases hs : s.slot j.1 with
  | none => rfl
  | some u => simp only [bits_eq j.2 hs]

theorem read_eq (s : Layout m q) (R : Route m) (e : Line m) (d : ℕ) :
    gather s (bits s R e) d = gather s (rule R e) d := by
  unfold gather;rw [col]

theorem load_eq (s : Layout m q) (R : Route m) (e : Line m) (d : ℕ)
    (v : Line m → Code W Scalar) :
    load d s (bits s R e) v = load d s (rule R e) v := by
  unfold load;rw [row_eq]

end Rank2.Local.Lens.Mask
