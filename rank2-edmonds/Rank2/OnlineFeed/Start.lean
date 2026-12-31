import Rank2.OnlineFeed.Ready

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Listing I] [Listing J] {t u r : ℕ}
    {y : Bank A I J} {z : Bank A (Fin t) J} {l : Bank A (Fin r) J}

@[macro_inline] def firstEC (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (e : I → J) (hy : ∀ i j, EC (y i j) c a)
    {z : Bank A (Fin t) J} (hz : ∀ i j, EC (z i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (hc : 8192 ≤ c) (hg : a+b+128 ≤ c) :
    EC (first (builder U q s t I J (Fin t)) e y z) c 2048 := by
  simp only [Builder.first,builder]
  emit_ec [@Kernel.rowsEC,hy,hz]

@[macro_inline] def normalizedEC (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (I : Type) [Fintype I] [Address I] (e : Fin r ↪ J)
    {x : Bank A J (Fin t)} {z : Bank A (Fin t) J}
    (hx : ∀ i j, EC (x i j) c a) (hz : ∀ i j, EC (z i j) c b)
    (hj : Listing.fee J ≤ 32) (hc : 8192 ≤ c) (hg : a+b+128 ≤ c) :
    EC (normalized (builder U q s t I J (Fin t)) e x z) c 2048 := by
  simp only [normalized,builder]
  emit_ec [@Kernel.rowsEC,hx,hz]

@[macro_inline] def stackEC (hy : ∀ i j, EC (y i j) c a)
    (hl : ∀ i j, EC (l i j) c b)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) (hg : a+b+128 ≤ c) :
    EC (matrix (stackBank y l)) c 64 := by
  refine (EC.tab (a:=Listing.fee J+1) (fun i => EC.tab (a:=a+b) (fun j => ?_) (by omega))
    (by have h : Listing.fee (I ⊕ Fin r) = Listing.fee I+1+1 := rfl;omega)).up
      (by have h : Listing.fee (I ⊕ Fin r) = Listing.fee I+1+1 := rfl;omega)
  cases i with
  | inl i => exact (hy i j).up (by omega)
  | inr i => exact (hl i j).up (by omega)

end Rank2.OnlineFeed

