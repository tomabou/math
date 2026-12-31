import Rank2.Internal.PermitLook

/-! Inspection of a freshly reduced table with an executable exclusion test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens
open Matrix Transfer Pencil Reach Run Polynomial Code Internal Large Large.Flow Layout.Seat
variable {m d q h t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {s : Layout m q} {H : Flat q K} {B : Mid m K} {V : Line m → Line m → K}
  {E : Finset (Line m)} {a u : Line m → K} {b₀ : Index m K}
  {z : Fin d → K} {P₀ : ℕ[X]} {D₀ : ℝ} {f₀ : Square.Routine d q 1}

def askPaid (s : Layout m q) (θ : Line m → Bool) (f : Square.Routine d q 1)
    (p : Exclude m) :
    Forest.Flow (Input d m (Box m)) (fun _ : Option (Line m) => Input d m (Box m)) :=
  inspect s θ f (fun C => screening s C p)

theorem askPaid_ok (hf : Square.Certified f₀ D₀ (1/2) P₀) (s : Layout m q)
    (θ : Line m → Bool) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (ht : Fits P₀ d q h t)
    (hi : Indexed g t B V b₀) {p : Exclude m}
    (hp : ∀ e, Internal.Tests g (p e) u (e ∈ E) (limitW q) t) :
    Pays g (askPaid s θ f₀ p) ((z,B,u),u,b₀)
      (tells (W:=Input d m (Box m)) (Success B (chooseRow θ u) s.area V E)
        ((z,B,u),u,b₀) (price D₀ q+(findW m q E.card + extraW q E.card:ℕ))) (Keys.Tree.checkH t) :=
  inspect_ok hf s θ hh hz hb hu ht (fun _ hs hw =>
    screening_ok hs hi hw (fun i => (hu i).trans ((le_max_left ..).trans ht)) hp)

end Rank2.Local.Lens
