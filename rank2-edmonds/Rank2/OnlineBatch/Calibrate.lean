import Rank2.OnlineBatch.Pin

/-! Local chart changes and generator normalization. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {N w H D c a b : ℕ} {u : Scheme N w H D} {A : Wire}
    {E I : Type} [Fintype E] [Fintype I] [Address E] [Address I] [Listing E] [Listing I]
    [DecidableEq E] [DecidableEq I] {p : Code A (Mat E E)} {q : Code A (Mat E I)}

@[macro_inline] def normalized (f : SchemeEC u) (e : EC q c a)
    (hc : 3*fee E+3*fee I+10 ≤ c := by decide) :
    EC (u.normalized q) c (2*a+2*fee E+2*fee I+16) := by
  let t := e.seq (transpose (by omega))
  exact (minus (ident E (by omega)) (f.times (f.pinv t (by omega)) t (by omega))
    (by omega)).mono le_rfl (by omega)

@[macro_inline] def calibrate (f : SchemeEC u) (S : Finset E) (e : EC p c a)
    (hc : 3*fee E+10 ≤ c := by decide) :
    EF (u.calibrate S p) c (3*a+12*fee E+64) := by
  let i := ident (A:=A) (c:=c) E (by omega)
  let t := minus i e (by omega)
  let r := f.pinv (t.seq (masking S (by omega))) (by omega)
  let s := (nonzeroCols (by omega)).runOn r
  let z := minus i (f.times t r (by omega)) (by omega)
  exact (s.bind (f:=fun J => .exec (Scheme.minus (Scheme.ident E)
    (u.times _ _)) J) (out:=id) (fun J => EF.exec z J)).mono le_rfl (by omega)

@[macro_inline] def renew (f : SchemeEC u) (e : EC p c a) (d : EC q c b)
    (hc : 3*fee E+3*fee I+10 ≤ c := by decide) :
    EF (u.renew p q) c (4*a+3*b+3*fee E+fee I+48) := by
  let t := f.times e d (by omega)
  let r := f.pinv t (by omega)
  let s := (nonzeroRows (by omega)).runOn r
  let z := f.times (minus (ident E (by omega)) (f.times t r (by omega))
    (by omega)) e (by omega)
  exact (s.bind (f:=fun J => .exec (u.times _ p) J)
    (out:=id) (fun J => EF.exec z J)).mono le_rfl (by omega)

omit [Listing E] [DecidableEq E] in
theorem inverse_positive (f : SchemeEC u) (p : Code A (Mat E E)) :
    AtLeast (u.pinv p) 1 :=
  AtLeast.weaken (AtLeast.seq (AtLeast.seq (AtLeast.none p) f.priced)
    (AtLeast.none _)) (by omega)

theorem calibrate_positive (f : SchemeEC u) (S : Finset E) (p : Code A (Mat E E)) :
    Toll (u.calibrate S p) 1 := by
  let r := nonzeroCols (I:=E) (E:=E) (c:=fee E+fee E+8) le_rfl
  simp only [Scheme.calibrate]
  refine @Toll.bind _ _ _ _ _ 1 0 _ _ ?_ (fun _ => Toll.exec _ (AtLeast.none _))
  exact @Toll.runOn _ _ _ _ 1 0 _ _ r.passes (f.inverse_positive _)

end Rank2.Online.Batch.SchemeEC
