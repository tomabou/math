import Rank2.OnlineLocal.LensMask
import Rank2.Internal.HitPrepare

/-! Transfer of a scalar query to the padded solver and scattering
its successful point to the original coordinates. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens
variable {m q d a b c : ℕ} {W : Wire} {p : Line m → Code W Scalar}

def gatherAt (s : Seats m q) (z : Selector m) (d : ℕ) :
    EC (gather s.spec z.spec d) (fee m q+16) 32 := by
  let x : EC (Layout.readCore s.spec (Code.seq .snd .fst : Code (Seed d m) _))
      (fee m q+16) 4 := Assign.gatherCore s (EC.seq .snd .fst)
        (by unfold fee;omega)
  let y : EC (singleCol s.spec z.spec (Code.seq .snd .snd : Code (Seed d m) _))
      (fee m q+16) 4 := column s z (EC.seq .snd .snd) (by omega)
  have hc : 128 ≤ fee m q+16 := by unfold fee;omega
  show EC (gather s.spec z.spec d) (fee m q+16) 32
  emit_ec [x,y]

@[macro_inline] def loadAt (s : Seats m q) (z : Selector m) (d : ℕ)
    (f : ∀ i, EC (p i) c a) (hc : fee m q+a+16 ≤ c) :
    EC (load d s.spec z.spec p) c 20 := by
  let y : EC (row s.spec z.spec (Code.seq .fst (.seq .snd .snd) : Code (Input d m W) _))
      c 2 := rowAt s z (EC.seq .fst (EC.seq .snd .snd)) (by omega)
  let x : EC (Layout.readCore s.spec (Code.seq .fst (.seq .snd .fst) : Code (Input d m W) _))
      c 4 := Assign.gatherCore s (EC.seq .fst (EC.seq .snd .fst)) (by unfold fee at hc;omega)
  let t : EC (lastCol s.spec p) c 4 := last s f (by omega)
  show EC (load d s.spec z.spec p) c 20
  emit_ec [x,y,t]

abbrev Ready (kit : Reach.Tools d q) (c b : ℕ) :=
  EC (Reach.resolve kit.search kit.piv kit.align) c b

def pointFee (m q : ℕ) := fee m q + Assign.fee m q + 128

@[macro_inline] def pointAt {kit : Reach.Tools d q} (s : Seats m q) (z : Selector m)
    (g : Ready kit c b) (f : ∀ i, EC (p i) c a) (hc : pointFee m q+a ≤ c) :
    EC (point s.spec z.spec kit p) c (b+24) :=
  let x := loadAt s z d f (by unfold pointFee at hc;omega)
  let h := (Assign.scatterAt s).mono (d:=c) (by unfold pointFee at hc;omega) le_rfl
  (x.seq (g.seq h)).pad (by omega)

@[macro_inline] def viaAt {kit : Reach.Tools d q} (s : Seats m q) (z : Selector m)
    (g : Ready kit c b) {J : Type} [Fintype J] [Address J] (j : J)
    (hc : pointFee m q ≤ c) : EC (via s.spec z.spec kit J j) c (b+24) :=
  pointAt (a:=0) (p:=fun i => Code.get .arg i j) s z g
    (fun i => Assign.entry .arg (by unfold pointFee at hc;omega) i j) hc

noncomputable def view (x : Seats m q × Selector m) := (x.1.spec,x.2.spec)

def stageFee (m q : ℕ) := Selector.narrowFee m q+Assign.fee m q+1

def staged (W : Wire) (q : ℕ) (S : Bag (Fin m)) (R : Routing m) (e : Line m) :
    EF' (Round.staged (W:=W) q S.view R.spec e) view (stageFee m q) (price m+43) := by
  let a := (Assign.one W (Seats.empty m q) S).mono (d:=stageFee m q)
    (by unfold stageFee;omega) le_rfl
  let u := a.bind (b:=8) (out:=view)
    (f:=fun s => (Mask.limited (W:=W) s R.spec e).map fun z => (s,z)) fun s =>
      ((Selector.limitedAt W s R e).mono (d:=stageFee m q)
        (by unfold stageFee;omega) le_rfl).map (out:=view)
        (f:=fun z => (s.spec,z)) (fun z => (s,z)) (fun _ => rfl)
  exact u.relabel (by simp [Round.staged])

end Rank2.OnlineLocal.LensRun
