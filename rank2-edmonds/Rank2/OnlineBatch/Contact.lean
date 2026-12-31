import Rank2.OnlineBatch.Shield
import Rank2.OnlineBatch.Report
import Rank2.Large.Obtain

/-! Three determinant conditions suffice for a contact point.
The preparatory matrices and the selected rows are restricted to
the labels that achieved the failing test. -/
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Rank2.Online.Batch
open Large Listing Polynomial
variable {m d M n w H D c a b v k r : ℕ} {E : Wire} {I J : Type}
    [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    {u : Scheme n w H D} {P : ℕ[X]} {y : Contact.Aligner d M r P}

/-- Run an instantiated three-way alignment. -/
structure AlignEC (y : Contact.Aligner d M r P) where
  merge : ∀ m, EC (y.merge m) 8192 128

@[macro_inline] def conditions
    {d₀ z v : Code E (Mat (Line m) (Line m))} {x : Code E (Point m)}
    (e : EC d₀ c 3) (t : EC x c 0) (p : EC v c 80) (q : EC z c 320)
    (hc : 330 ≤ c := by decide) : EC (Contact.testCode d₀ x v z) c 2 := by
  refine EC.tab (I:=Fin 3) (a:=323) (fun i => ?_) (by change 323+1+1 ≤ c;omega)
  rw [Contact.three]
  exact EC.branchI (fun _ => EC.pair (EC.tab (a:=0)
    (fun _ => EC.lit false (by omega)) (by change 0+1+1 ≤ c;omega)) e)
    (fun _ => EC.branchI (fun _ => t.pair p) (fun _ => t.pair q))

@[macro_inline] def SchemeEC.contact (f : SchemeEC u)
    {l : Code E (Mat Unit (Line m))} {p q : Code E (Mat (Line m) (Line m))}
    {r : Code E (Mat (Line m) J)} {z : Code E (Point m)}
    (L : EC l c 8) (C : EC p c 9) (D : EC q c 3)
    (R : EC r c 14) (X : EC z c 0)
    (hc : fee J+330 ≤ c := by decide) :
    EC (Contact.build u l p q r z) c 2 := by
  have hl : fee (Line m) = 3 := rfl
  have hh : fee Unit = 1 := rfl
  let s := f.resolvent C (scales X (by omega)) (by omega)
  let b := f.invE (f.mulE (f.mulE L s (by omega)) R (by omega)) (by omega)
  let y := f.mulE C s (by omega)
  let h := addE C (f.mulE y C (by omega)) (by omega)
  let t := addE L (f.mulE (f.mulE L s (by omega)) C (by omega)) (by omega)
  let v := addE R (f.mulE y R (by omega)) (by omega)
  let g := subE h (f.mulE (f.mulE v b (by omega)) t (by omega)) (by omega)
  exact conditions D X (h.mono le_rfl (by omega)) (g.mono le_rfl (by omega)) (by omega)
