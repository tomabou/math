import Rank2.Large.Side

/-! Independent calls act on disjoint portions of the current tape. -/
set_option autoImplicit false
namespace Rank2.Large.Flow
open Run
variable {A B C D : Wire} {K α β γ : Type} [Field K] [DecidableEq K]
  {h : K → ℕ} {x : A K} {y : B K} {z : C K} {u : D K}
  {w t H b : ℕ} {p : Flow A B α} {q : Flow C D β} {a : α} {c : β}

def couple (p : Flow A B α) (q : Flow C D β) (f : α → β → γ) :
    Flow (Both A C) (Both B D) γ :=
  (p.left C).bind fun a => (q.right B).map (f a)

theorem Holds.couple (hp : Holds p h x y a w H) (hq : Holds q h z u c t b)
    (f : α → β → γ) :
    Holds (p.couple q f) h (x,z) (y,u) (f a c) (w+t) (max H b) :=
  Holds.bind (hp.left (C := C) z) ((hq.right (C := B) y).map (f a))

end Rank2.Large.Flow
