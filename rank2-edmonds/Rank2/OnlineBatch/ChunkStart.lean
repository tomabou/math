import Rank2.OnlineBatch.PartRows

/-! Start a row panel by a single pivot computation and maintain it
using the difference of consecutive masks. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {n m w H D N c : ℕ} {I U T : Type}
    [Fintype I] [Address I] [Listing I] [Fintype U] [Address U] [Listing U] [DecidableEq U]
    [Fintype T] [Address T] [Listing T] [DecidableEq T] {u : Scheme N w H D}

@[macro_inline] def SchemeEC.beginAt (f : SchemeEC u) (S : Finset T)
    (hc : 2*fee U+fee T+16 ≤ c := by decide) :
    EF (Chunks.beginAt (U:=U) u S) c (5*fee U+40) := by
  let g : EC (Code.getRows id ((↑) : S → T) : Code (Mat U T) (Mat U S))
      c (fee U+1) := by emit_ec
  let l := EC.arg.seq g
  let p := f.pinv l (by change 8+fee U+1 ≤ c;omega)
  let n := (nonzeroCols (c:=c) (I:=↥S) (E:=U)
    (by change 1+fee U+8 ≤ c;omega)).runOn p
  let q := f.times p EC.arg (by change 8+1+fee T+fee U ≤ c;omega)
  let r := minus EC.arg (f.times l q (by change 8+fee U+fee T+1 ≤ c;omega)) (by omega)
  rw [Chunks.beginAt]
  exact (n.after (f:=fun _ => Scheme.minus .arg (u.times _ _)) (fun _ => r)).mono
    le_rfl (by omega)

@[macro_inline] def SchemeEC.start (f : SchemeEC u) (x : I ↪ Fin n × U)
    (j : Fin n) (S : Finset (Line m)) (hi : Fintype.card I ≤ 4*width m)
    (hu : 0 < Fintype.card U)
    (hc : 2*fee U+8*fee I+20 ≤ c := by decide) :
    EF (Chunks.start u x j S) c (6*fee U+8*fee I+52) := by
  let r := f.beginAt (c:=c) (U:=U) S (by change 2*fee U+3+16 ≤ c;omega)
  exact (r.pre (partCode x j hi hu (by omega))).mono le_rfl (by omega)

@[macro_inline] def extend (S D : Finset T) (J : Finset U)
    (hc : 3*fee U+fee T+16 ≤ c := by decide) :
    EF (Chunks.extend S D J) c (3*fee T+19) :=
  EF'.bind (view:=id) (a:=3*fee T+16) (b:=2) (f:=fun l => Dense.run Finset.univ l J) (EF.difference D S (by omega)) (fun l => denseList l J hc)

end Rank2.Online.Batch
