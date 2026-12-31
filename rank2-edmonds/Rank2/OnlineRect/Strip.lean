import Rank2.OnlineRect.Outer
import Rank2.Online.Prepare

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
    {p : Product (Fin d) J T} (g : ℕ → ℕ)

noncomputable def stackAt (p : Product (Fin d) J T) (v : Names I) : Product I J T :=
  if h : v.n ≤ g v.n*d then stack v p h else Code.matrix fun _ _ => .lit false

noncomputable def stripOut (p : Product (Fin d) J T) : Product I J T :=
  stackAt g p (Names.fixed I)

noncomputable def stripIn (p : Product (Fin d) J T) : Product J I T :=
  MM.swap (stripOut g p)

omit [Address J] [Address T] in
theorem at_least (v : Names I) :
    AtLeast (stackAt g p v) (Fintype.card I) := by
  unfold stackAt
  split
  · apply AtLeast.weaken (AtLeast.seq (AtLeast.none _) (AtLeast.tab _))
    omega
  exact AtLeast.tab _

variable [Listing I] [Listing J] [Listing T]

@[macro_inline] def atEC (e : EC p c 0) (v : Names I)
    (hc : 80+Listing.fee I+Listing.fee J+Listing.fee T ≤ c) :
    EC (stackAt g p v) c (40+Listing.fee I+Listing.fee T) := by
  emit_ec [@stackEC,e]

@[macro_inline] def outerEC (e : EC p c 0)
    (hc : 80+Listing.fee I+Listing.fee J+Listing.fee T ≤ c) :
    EC (stripOut (I:=I) g p) (c+(Listing.fee I+1))
      (40+Listing.fee I+Listing.fee T+(Listing.fee I+1)+1) :=
  EC.prepare (p:=stackAt g p) (fun _ => Names.index I) (Names.index_val I)
    index_cost rfl (fun v => atEC g e v hc) (at_least g _)

variable (M : UniformMM.Config) (n : ℕ)

def runOut (hc : 128+2*Listing.fee I+Listing.fee J+Listing.fee T ≤ c) :
    EC (stripOut (I:=I) g (product M n (Fin d) J T)) c
      (64+2*Listing.fee I+Listing.fee T) := by
  let l := c-(Listing.fee I+1)
  exact (outerEC g (Online.Ordinal.mul M n
    (by simp only [Auto.feeFin];unfold l;omega : 8+Listing.fee (Fin d)+Listing.fee J+Listing.fee T ≤ l))
    (by unfold l;omega)).mono (by unfold l;omega) (by omega)

def runIn (hc : 256+4*Listing.fee I+2*Listing.fee J+3*Listing.fee T ≤ c) :
    EC (stripIn (I:=I) g (product M n (Fin d) J T)) c
      (128+4*Listing.fee I+2*Listing.fee J+3*Listing.fee T) := by
  emit_ec [@runOut]

end Rank2.OnlineRect

