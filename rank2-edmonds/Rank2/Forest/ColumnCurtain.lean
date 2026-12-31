import Rank2.Forest.ColumnRefresh
import Rank2.Forest.Curtain

/-! A curtain has the exact shape decoded by the two column scans.
The old shape is needed to classify previously stored cells. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


open Space

variable {m p : ℕ} {A D : Wire} {K I : Type} [Fintype I] [Field K] [DecidableEq K]
    {Y : Memory m p} {e : I → Line m}

namespace ColumnSheet

theorem call {J : Type*} {W : J → Wire} {P : ∀ j, W j K → Prop}
    {k : Layout Y → Flow A W} {w h n : ℕ} {g : Gauge K} {x : A K}
    (l : Stands D Y e) (hi : Fintype.card I ≤ n)
    (hk : Arrives g (k (sheet l)) x P w h) :
    Arrives g ((gather l).bind k) x P (price m n+w) h := by
  refine (Arrives.bind (v:=w) (b:=h) (gather_ok g x l) ?_).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _) (max_le (Nat.zero_le _) le_rfl)
  rintro _ _ ⟨rfl,rfl⟩
  exact hk

end ColumnSheet

namespace Curtain

def display (v : Renovate.Storage Y e) (W : ColumnSheet.Layout Y) : Curtain Y e :=
  ⟨v.wire,Canvas.Packed W,Renovate.load v,Canvas.reveal W .arg⟩

theorem display_eq (v : Renovate.Storage Y e) :
    display v (ColumnSheet.sheet (Renovate.load v)) = store v := rfl

end Curtain
end Rank2.Forest
