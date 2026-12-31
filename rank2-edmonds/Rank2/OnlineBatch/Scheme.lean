import Rank2.OnlineBatch.Reserve

/-! A dense kernel is implemented by the same two finite formulae at
all shapes. The local evaluator may choose a larger accounting constant
to pay for compound ordered types. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {N w H D a b c r k z : ℕ} {u : Scheme N w H D}

structure SchemeEC (u : Scheme N w H D) where
  size : ℕ
  mul_eq : ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T],
    u.mm (I:=I) (J:=J) (S:=T) = Ordinal.product Ordinal.block size I J T
  solve_eq : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J],
    u.solve (I:=I) (J:=J) = Ordinal.inverse Ordinal.block size I J
  paid : ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T],
    AtLeast (u.mm (I:=I) (J:=J) (S:=T))
      (1+Fintype.card I+Fintype.card J+Fintype.card T)
  priced : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J],
    AtLeast (u.solve (I:=I) (J:=J)) (1+Fintype.card I+Fintype.card J)

def schemeAt (hm : Ordinal.Square r) (he : Ordinal.Eliminate r D)
    (hr : 13 ≤ r) (hk : k ≤ 4096) (hz : 9*k ≤ 4*z) :
    SchemeEC (Scheme.ofOrdinal hm he hr hk hz) :=
  ⟨r^k,fun {_ _ _} _ _ _ _ _ _ => rfl,fun {_ _} _ _ _ _ => rfl,
   fun {_ _ _} _ _ _ _ _ _ => product_price Ordinal.block (r^k),
   fun {_ _} _ _ _ _ => inverse_price Ordinal.block (r^k)⟩

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J]
    [Address T] [Listing I] [Listing J] [Listing T] {A : Wire}
    {p : Code A (Mat I J)} {q : Code A (Mat J T)}

@[macro_inline] def SchemeEC.mm (f : SchemeEC u)
    (hc : 8+fee I+fee J+fee T ≤ c := by decide) :
    EC (u.mm (I:=I) (J:=J) (S:=T)) c 0 := by
  rw [f.mul_eq]
  exact Ordinal.mul Ordinal.block f.size hc

@[macro_inline] def SchemeEC.solve (f : SchemeEC u)
    (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (u.solve (I:=I) (J:=J)) c 0 := by
  rw [f.solve_eq]
  exact Ordinal.gauss Ordinal.block f.size hc

@[macro_inline] def SchemeEC.times (f : SchemeEC u) (e : EC p c a) (d : EC q c b)
    (hc : 8+fee I+fee T+fee J ≤ c := by decide) : EC (u.times p q) c (a+b+2) :=
  (e.pair d).seq (f.mm hc)

@[macro_inline] def SchemeEC.pinv (f : SchemeEC u) (e : EC p c a)
    (hc : 8+fee I+fee J ≤ c := by decide) : EC (u.pinv p) c (a+3) :=
  (e.seq (f.solve hc)).seq EC.snd

@[macro_inline] def SchemeEC.minus {s : Code A (Mat I J)}
    (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.minus p s) c (a+b+fee I+3) := by emit_ec [e,d]

@[macro_inline] def SchemeEC.plus {s : Code A (Mat I J)}
    (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.plus p s) c (a+b+fee I+3) := by emit_ec [e,d]

end Rank2.Online.Batch
