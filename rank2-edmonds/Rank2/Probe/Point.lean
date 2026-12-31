import Rank2.Internal.SeatScatter
import Rank2.Internal.SeatApply
import Rank2.Probe.Return
import Rank2.Reach.Speed
/-! Recover a numerical nonvanishing trial, using the small warm rank
routine only on the chosen restriction. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}

variable {W : Wire} {b₀ : W K} {p₀ : Line m → Code W Scalar} {kit : Reach.Tools d q}
  {G C : ℕ} {P₁ P₂ : ℕ[X]} {z₀ : Fin q → K}


def point (s : Layout m q) (θ : T → Bool) (kit : Reach.Tools d q)
    (p : T → Code W Scalar) : Code (Input d m W) (Point m) :=
  .seq (load d s θ p) (.seq (Reach.resolve kit.search kit.piv kit.align) (Layout.Seat.scatter s))

def basePointW (m q w : ℕ) := loadW q + (29*w+w+2*w+4+w+(m*3+8*q))
def pointW (m q w : ℕ) := Layout.Seat.stipend q + basePointW m q w
def pointH (P₁ P₂ : ℕ[X]) (d q G h : ℕ) := max h (Reach.resolveH P₁ P₂ d q G h)

structure Found (B : Mid m K) (S : Area m) (a v : T → K) (z : Fin d → K)
    (x : Fin m → K) : Prop where
  within : Within S x
  small : ∀ i, x i = 0 ∨ x i ∈ Set.range z
  reg : regular B (scales x)
  hit : replicateRow Unit a * res B (scales x) * replicateCol Unit v ≠ 0

theorem point_core_ok (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (hv : Low g h W b₀)
    (hp : ∀ e, Cost g (p₀ e) b₀ (v e) 4 h)
    (hs : ¬ Clip B (replicateCol Unit v) s.area (chooseRow θ u)) :
    ∃ x, Cost g (point s θ kit p₀) ((z,B,u),b₀) x (basePointW m q w) (pointH P₁ P₂ d q G h) ∧
      Found B s.area (chooseRow θ u) v z x := by
  have hn := load_ok s θ hh hz hb hu hv hp
  obtain ⟨y,hy,hy',hr,hc⟩ := Reach.resolve_ok hk.size hk.search hk.piv hk.align hz
    (A:=replicateRow Unit (s.slice (chooseRow θ u))) (B:=s.core B)
    (D:=replicateCol Unit (s.slice v)) hn.low.2
  have hlow : Stage.Bounded g h y := by
    intro i
    obtain ⟨j,hj⟩ := hy' i
    rw [←hj]; exact hz.2 j
  refine ⟨s.lift y,(hn.seq (hy.seq (Layout.Seat.scatter_ok s hh hlow))).weaken le_rfl
    (by unfold pointH;omega),s.out y,expand_alphabet s hy',(s.regular_iff B y).mpr hr,?_⟩
  intro hz'
  apply hs
  rw [Layout.clip,column]
  apply Reach.silent_at_max hc hr
  have hma := s.matching (RingHom.id K) (B:=B) (u:=y) hr (chooseRow θ u)
    (replicateCol Unit v)
  rw [column] at hma
  exact hma.symm.trans hz'

theorem point_ok (hk : Reach.Fits kit w G P₁ P₂) (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (hv : Low g h W b₀)
    (hp : ∀ e, Cost g (p₀ e) b₀ (v e) 4 h)
    (hs : ¬ Clip B (replicateCol Unit v) s.area (chooseRow θ u)) :
    ∃ x, Cost g (point s θ kit p₀) ((z,B,u),b₀) x (pointW m q w) (pointH P₁ P₂ d q G h) ∧
      Found B s.area (chooseRow θ u) v z x := by
  obtain ⟨x,hx,hf⟩ := point_core_ok hk s θ hh hz hb hu hv hp hs
  exact ⟨x,hx.weaken (by unfold pointW;omega) le_rfl,hf⟩

end Lens
end Rank2.Local
