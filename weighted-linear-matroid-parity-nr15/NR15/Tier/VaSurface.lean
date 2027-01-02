import NR15.Tier.VaProof
/-! Use local pivot readings in the same departure correction as
the unrestricted sweep. Only an indexed lookup is performed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}


abbrev Evidence (F : Type) := Offer F × Extras × Mem ℕ × Samples F
def package (x : Hand F) (u : Offer F) (z : Extras) (d : Mem ℕ) : Evidence F :=
  (u,z,d,samples x u)
def evidence (x : Hand F) (X : Cabinet F) (K : Grid F) : Evidence F :=
  package x (offer X K) (extras (Fold.book X)) (Wave.departures (Fold.book X))

def tweak (x : Hand F) (y : Evidence F) (q i k : ℕ) :=
  let u := y.1
  let z := y.2.1
  let s := y.2.2.2
  let w := u.1
  let e := exitAt (z q) k
  if headAt w.2 q < Level.count w.1 then
    Wave.flow w.1 i (firstAt w.2 q) e * fromR x u s q k
  else fromC x u s q i * Wave.flow w.1 k (firstAt w.2 q) e

def wave (x : Hand F) (y : Evidence F) (i k : ℕ) :=
  let D := y.2.2.1
  if k < Level.count y.1.1.1 then 0 else
  if Wave.shifts y.1.1 D i k then done y.2.2.2 i k + tweak x y (D k-1) i k
  else done y.2.2.2 i k

variable {i k : Fin n}

theorem tweak_at (a : Site x X ρ j f) (K : Grid F)
    (h : tracked p j q) (u : currentPin n X i = j) (v : currentPin n X k = j)
    (e : Wave.ink X i) (g : ¬Wave.ink X k) :
    tweak x (evidence x X K) q.val i.val k.val =
      Wave.addend (Fold.book X) (extras (Fold.book X)) (Wave.resultGrid X K) q.val i.val k.val := by
  simp only [tweak,Wave.addend,evidence,package,show (offer X K).1 = Fold.book X from rfl]
  split
  next c => exact congrArg (_ * ·) (fromR_eq a K h v c g)
  next c => exact congrArg (· * _) (fromC_eq a K h u e c)

theorem wave_at (a : Site x X ρ j f) (p : Level.Sound n X) (K : Grid F)
    (u : currentPin n X i = j) (v : currentPin n X k = j)
    (e : Wave.ink X i) :
    wave x (evidence x X K) i.val k.val = Wave.survey X K i.val k.val := by
  rw [Wave.survey,Wave.surfaced,rectangle_in _ (show i.val < Level.count (Fold.book X).1 from e)
    (k.isLt.trans_eq (Wave.to_width p).symm)]
  simp only [wave,Wave.correct,show (evidence x X K).1.1 = Fold.book X from rfl,
    show (evidence x X K).2.2.1 = Wave.departures (Fold.book X) from rfl]
  split
  · rfl
  next g =>
    rw [show (evidence x X K).2.2.2 = samples x (offer X K) from rfl,done_eq a p K u v e g]
    split
    next z =>
      obtain ⟨q,r,s⟩ := (Wave.shifts_iff p i k).mp z
      have y : tracked p j q := (shared (bottom p q) r).trans u
      rw [Wave.left_at s,Nat.add_sub_cancel,tweak_at a K y u v e g]
    rfl

end NR15.Tier.Deal.Mini
