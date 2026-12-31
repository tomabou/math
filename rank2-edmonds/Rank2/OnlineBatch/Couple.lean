import Rank2.OnlineBatch.Program

/-! Two computations on disjoint parts of a tape, with an
explicit constructor for the combined control state. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C D : Wire} {α β γ I J T : Type} {c a b : ℕ}
    {p : Flow A B α} {q : Flow C D β}
    {u : I → α} {v : J → β} {w : T → γ} {f : α → β → γ}

@[macro_inline] def EF'.couple (e : EF' p u c a) (g : EF' q v c b) (j : I → J → T)
    (h : ∀ x y, w (j x y) = f (u x) (v y)) :
    EF' (Flow.couple p q f) w c (a+b+24) := by
  unfold Flow.couple
  exact (EF'.bind (e.left C) (fun i =>
    (g.right B).map (out:=w) (f:=f (u i)) (j i) (h i))).mono le_rfl (by omega)

@[macro_inline] def EF'.bundle (e : EF' p u c a) (g : EF' q v c b) :
    EF' (Flow.couple p q Prod.mk) (Prod.map u v) c (a+b+24) :=
  EF'.couple e g Prod.mk (fun _ _ => rfl)

end Rank2.Online
