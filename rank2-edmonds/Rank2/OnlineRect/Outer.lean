import Rank2.OnlineMatrix.Strips
import Rank2.OnlineRect.Ordered

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
    (v : Names I)

@[instance_reducible] noncomputable def numbered : Numbered I := ⟨v.n,v.eqv.symm⟩

noncomputable def link (hv : v.n ≤ k*d) :=
  @strip I (numbered v) d k hv

noncomputable def sheet (J T : Type) [Fintype T] (k d : ℕ) :
    Code (Args I J T) (Mat (Fin k × Fin d) T) :=
  matrix fun i j =>
    if h : (finProdFinEquiv i).val < v.n then
      Code.get .fst (v.atPos ⟨(finProdFinEquiv i).val,h⟩) j
    else .lit false

noncomputable def stack (p : Product (Fin d) J T) (hv : v.n ≤ k*d) : Product I J T :=
  ((Code.pair (sheet v J T k d) (Code.matrix (fun i j => Code.get .snd i j))).seq
    (pieces p k)).seq (Code.getRows (link v hv) id)

omit [Address J] [Address T] in
theorem stack_eq (p : Product (Fin d) J T) (hv : v.n ≤ k*d) :
    stack v p hv = padProduct (link v hv) (Function.Embedding.refl J)
      (Function.Embedding.refl T) (pieces p k) := by
  let _ := numbered v
  exact tall_eq (I:=I) (k:=k) p hv

omit [Fintype I] in
theorem link_eq (hv : v.n ≤ k*d) (i : Fin v.n) :
    link v hv (v.eqv i) = finProdFinEquiv.symm (Fin.castLE hv i) := by
  change finProdFinEquiv.symm (Fin.castLE hv (v.eqv.symm (v.eqv i))) = _
  rw [Equiv.symm_apply_apply]

variable [Listing J] [Listing T]
@[macro_inline] def backEC (hv : v.n ≤ k*d) (hc : Listing.fee J+8 ≤ c) :
    EC (Code.getRows (link v hv) (id : J → J)) c 1 := by
  apply namedTab v (a:=Listing.fee J+1)
  · intro i
    simp only [link_eq]
    emit_ec
  omega

@[macro_inline] def stackEC {p : Product (Fin d) J T} (e : EC p c 0) (hv : v.n ≤ k*d)
    (hc : 64+Listing.fee J+Listing.fee T ≤ c) :
    EC (stack v p hv) c (32+Listing.fee T) := by
  apply EC.up
  apply EC.seq (a:=24+Listing.fee T) _ (backEC v hv (by omega))
  · emit_ec [e]
  · omega

end Rank2.OnlineRect

