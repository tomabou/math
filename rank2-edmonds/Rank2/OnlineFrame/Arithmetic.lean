import Rank2.OnlineFrame.Ranges
import Rank2.Forest.StepCode
import Rank2.Auto.Emit

/-! Evaluation of a single rank-one correction in both tables.
Both the row data and the square factors are addressed directly. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

structure Inputs (R : Input A I J) (c a : ℕ) where
  left : ∀ i j, EC (R.left i j) c a
  rows : ∀ i j, EC (R.rows i j) c a

@[macro_inline] def Inputs.pull {R : Input A I J} (e : Inputs R c a)
    {p : Code B A} (u : EC p c b) : Inputs (R.pull p) c (b+a+1) :=
  ⟨fun i j => u.seq (e.left i j), fun i j => u.seq (e.rows i j)⟩

@[macro_inline] def fixed [Address J] [Listing J] [Fintype J]
    {u : Bank A I J} {v : Bank A J T}
    (e : ∀ i j, EC (u i j) c a) (f : ∀ j t, EC (v j t) c b)
    (hc : a+b+1 ≤ c) (hj : Listing.fee J+2 ≤ c) (i : I) (t : T) :
    EC (Bank.fixed u v i t) c 0 :=
  EC.fixedSum (p:=fun j => Code.mul (u i j) (v j t))
    (fun j => EC.mul (e i j) (f j t) hc) (by omega)

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]

@[macro_inline] def materialize {u : Bank A I J}
    (e : ∀ i j, EC (u i j) c a)
    (hc : a+128 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) :
    EC (Code.matrix u) c 33 :=
  (EC.tab (fun i => EC.tab (fun j => e i j) (by omega)) (by omega)).mono le_rfl (by omega)

@[macro_inline] def Inputs.read {p : Code A (State I J)} (e : EC p c b)
    (hc : b+8 ≤ c) : Inputs (Input.read p) c 0 :=
  ⟨fun i j => ((e.seq EC.fst).atIdx i (by omega)).atIdx j (by omega),
    fun i j => ((e.seq EC.snd).atIdx i (by omega)).atIdx j (by omega)⟩

@[macro_inline] def divisor {u : Bank A I Unit} {r : Bank A Unit I}
    (e : ∀ i j, EC (u i j) c a) (f : ∀ i j, EC (r i j) c b)
    (hc : a+b+2 ≤ c) (hi : Listing.fee I ≤ 32) (h : 1024 ≤ c) :
    EC (divisorCode u r) c 0 :=
  EC.add (EC.lit true (by omega)) (fixed f e (by omega) (by omega) () ()) (by omega)

@[macro_inline] def revise {u : Bank A I Unit} {r : Bank A Unit I} {m : Bank A I J}
    {d : ℕ} (e : ∀ i j, EC (u i j) c a) (f : ∀ i j, EC (r i j) c b)
    (s : ∀ i j, EC (m i j) c d)
    (hc : a+b+d+128 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) : EC (reviseCode u r m) c 68 := by
  let v := divisor e f (by omega) hi h
  let t := EC.divide (EC.lit true (by omega)) v (by omega)
  let q := materialize (fixed f s (by omega) (by omega)) (by omega) (by decide) hj
  let z (i : I) (j : J) : EC (subtable u m i j) c 0 := by
    unfold subtable
    exact EC.sub (.seq .fst (s i j))
      (.mul (.seq .snd .fst)
        (.mul (.seq .fst (e i ())) (.atIdx (.atIdx (.seq .snd .snd) () (by omega)) j
          (by omega)) (by omega)) (by omega)) (by omega)
  exact EC.keep (EC.pair t q) (materialize z (by omega) hi hj)

@[macro_inline] def next {R : Input A I J} {u : Bank A I Unit} {v : Bank A Unit I}
    {w : Bank A Unit J} {d f : ℕ} (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c a) (y : ∀ i j, EC (v i j) c b)
    (z : ∀ i j, EC (w i j) c f) (hc : a+b+d+f+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) : EC (stepCode R u v w) c 171 := by
  let q := materialize (fixed r.left x (by omega) (by omega)) (by omega) hi (by decide)
  let l := r.pull (EC.fst (B:=Mat I Unit))
  let a' (i : I) (j : Unit) :
      EC (Code.get (Code.snd (A:=A) (B:=Mat I Unit)) i j) c 0 :=
    .atIdx (.atIdx .snd i (by omega)) j (by omega)
  let b' := fun i j => EC.seq (EC.fst (B:=Mat I Unit)) (y i j)
  let p := revise a' b' l.left (by omega) hi hi h
  let t := revise a' b'
    (fun i j => EC.add (l.rows i j) (.mul (a' i ()) (.seq .fst (z () j)) (by omega))
      (by omega)) (by omega) hi hj h
  exact EC.keep q (EC.pair p t)
end Rank2.OnlineFrame
