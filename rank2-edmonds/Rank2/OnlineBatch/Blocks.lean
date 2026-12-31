import Rank2.OnlineBatch.Calibrate

/-! Ordered products for the three local blocks. Only the outputs of
a cut are enumerated, even when the ambient matrix is very large. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {n w H D c a b x y z k j t : ℕ} {u : Scheme n w H D} {A : Wire}
    {I J T U : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U]
    [Address I] [Address J] [Address T] [Address U] [Listing U]
    {Y : Finset I} {Z : Finset J} {B W : Finset T}
    {l : Code A (Mat I T)} {p : Code A (Mat T T)} {r : Code A (Mat T J)}
    {d : Code A (Mat W W)} {q : Code A (Mat Z Y)}

@[macro_inline] def cut (Y : Finset I) (Z : Finset J)
    {f : Code A (Mat I J)} (e : EC f c a) (hc : 6 ≤ c := by decide) :
    EC (Scheme.cut Y Z f) c (a+3) := by emit_ec [e]

@[macro_inline] def rightBlock (f : SchemeEC u)
    (B W : Finset T) (Z F : Finset J) (e : EC r c x)
    (hc : 12 ≤ c := by decide) :
    EC (u.rightBlock B W Z F r) c (4*x+23) := by
  let t := f.pinv (cut W Z e (by omega)) (by change 8+1+1 ≤ c;omega)
  let s := f.times (cut B Z e (by omega)) t (by change 8+1+1+1 ≤ c;omega)
  exact (minus (cut B F e (by omega))
    (f.times s (cut W F e (by omega)) (by change 8+1+1+1 ≤ c;omega))
    (by change 8+1+1 ≤ c;omega)).mono le_rfl (by change _+1+3 ≤ _;omega)

@[macro_inline] def action (f : SchemeEC u)
    {g : Code A (Mat B U)} {h : Code A (Mat W U)} {v : Code A (Mat Y U)}
    (el : EC l c a) (ep : EC p c b) (er : EC r c x) (ed : EC d c y) (eq : EC q c z)
    (eg : EC g c k) (eh : EC h c j) (ev : EC v c t)
    (hc : 12+fee U ≤ c := by decide) :
    EC (u.action Y Z B W l p r d q g h v) c
      (a+2*b+2*x+3*y+z+k+2*j+t+50) := by
  let s := f.times (cut B W ep (by omega)) ed (by simp only [Auto.feeSet];omega)
  let r' := plus (cut B Z er (by omega))
    (f.times s (cut W Z er (by omega)) (by simp only [Auto.feeSet];omega))
    (by simp only [Auto.feeSet];omega)
  let l' := plus ev
    (f.times (f.times (cut Y W el (by omega)) ed (by simp only [Auto.feeSet];omega)) eh
      (by simp only [Auto.feeSet];omega)) (by simp only [Auto.feeSet];omega)
  let g' := plus eg (f.times s eh (by simp only [Auto.feeSet];omega))
    (by simp only [Auto.feeSet];omega)
  exact (minus g'
    (f.times (f.times r' eq (by simp only [Auto.feeSet];omega))
      l' (by simp only [Auto.feeSet];omega))
    (by simp only [Auto.feeSet];omega)).mono le_rfl (by simp only [Auto.feeSet];omega)

@[macro_inline] def inner (f : SchemeEC u) (B : Finset T)
    (el : EC l c a) (ep : EC p c b) (er : EC r c x) (ed : EC d c y) (eq : EC q c z)
    (hc : 13 ≤ c := by decide) :
    EC (u.localInner Y Z B W l p r d q) c (2*a+5*b+2*x+3*y+z+62) :=
  (f.action el ep er ed eq (cut B B ep (by omega))
    (cut W B ep (by omega)) (cut Y B el (by omega)) hc).mono le_rfl (by omega)

end Rank2.Online.Batch.SchemeEC
