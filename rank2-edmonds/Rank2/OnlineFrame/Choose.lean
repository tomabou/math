import Rank2.OnlineFrame.Patch
import Rank2.Forest.UpdateCode

/-! Search for the exchanged column without generating the
whole continuation or the test array. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]
  [Numbered I] [Numbered J] [Ranked I] [Ranked J] [DecidableEq I]
  {m : Bank A I J} {k : Tail A B I J}
variable {R : Input A I J} {u : Bank A I Unit} {v : Bank A Unit J} {d f : ℕ}

@[macro_inline] def fallInternal (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+d+3*f+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (singularCode m R L u v k) c (b+346) := by
  let q := induced y (by omega) L
  let p := fixed r.left x (by omega) (by omega)
  unfold singularCode
  refine sorted (fun i => nz (EC.mul (q () i) (p i ()) (by omega)) (by omega))
    (fun w => ?_) (by omega)
  cases w with
  | none =>
    exact (EC.keep (.pair (materialize r.left (by omega) hi hi)
      (materialize r.rows (by omega) hi hj)) (t L)).mono le_rfl (by omega)
  | some i =>
    exact (EC.keep (next r x (avoid q (by omega) i) y (by omega) hi hj h)
      (replace e t (by omega) hi hj h L i)).mono le_rfl (by omega)

structure FallInfo (A B : Wire) (I J : Type) where
  m : Bank A I J
  R : Input A I J
  u : Bank A I Unit
  v : Bank A Unit J
  k : Tail A B I J

@[noinline,nospecialize] def fallRun (g : Guard (FallInfo A B I J)) (e : ∀ i j, EC (g.spec.m i j) c a) (r : Inputs g.spec.R c d)
    (x : ∀ i j, EC (g.spec.u i j) c f) (y : ∀ i j, EC (g.spec.v i j) c f)
    (t : ∀ L, EC (g.spec.k L) c b) (hc : 2*a+b+d+3*f+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J)
    {K : Type} [Field K] [DecidableEq K] (height : K → ℕ) (data : Storage (A) K) :=
  (fallInternal e r x y t hc hi hj h L).run height data

@[noinline,nospecialize] def fallPacked (g : Guard (FallInfo A B I J)) (e : ∀ i j, EC (g.spec.m i j) c a) (r : Inputs g.spec.R c d)
    (x : ∀ i j, EC (g.spec.u i j) c f) (y : ∀ i j, EC (g.spec.v i j) c f)
    (t : ∀ L, EC (g.spec.k L) c b) (hc : 2*a+b+d+3*f+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (singularCode g.spec.m g.spec.R L g.spec.u g.spec.v g.spec.k) c (b+346) :=
  { run := fun height data => fallRun g e r x y t hc hi hj h L height data
    ok := (fallInternal e r x y t hc hi hj h L).ok
    same := (fallInternal e r x y t hc hi hj h L).same }

@[macro_inline] def fall (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+d+3*f+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (singularCode m R L u v k) c (b+346) :=
  Guard.call (P:=fun g : FallInfo A B I J =>
      (∀ i j, EC (g.m i j) c a) → (Inputs g.R c d) → (∀ i j, EC (g.u i j) c f) → (∀ i j, EC (g.v i j) c f) → (∀ L, EC (g.k L) c b) → (EC (singularCode g.m g.R L g.u g.v g.k) c (b+346)))
    (fun g e r x y t => fallPacked g e r x y t hc hi hj h L)
    (FallInfo.mk m R u v k) e r x y t

@[macro_inline] def initial (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+d+3*f+512 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (firstCode m R L u v k) c 0 := by
  let q := induced y (by omega) L
  let p := fixed r.left x (by omega) (by omega)
  let div := divisor p q (by omega) hi h
  exact EC.cond (EC.isZero div (by omega))
    (fun _ => fall e r x y t hc hi hj h L)
    (fun _ => EC.keep (next r x q y (by omega) hi hj h) (t L)) (by omega)

@[macro_inline] def update (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (t : ∀ L, EC (k L) c b) (hc : 2*a+b+d+3*f+1024 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    EC (updateCode m R L u v k) c 0 := by

  let p (i : I) (j : J) : EC (Bank.add m (Bank.outer u v) i j) c 0 :=
    EC.add (e i j) (EC.mul (x i ()) (y () j) (by omega)) (by omega)
  let first := repairMore (n:=0) p t t (by omega) hi hj h
  let second := repairMore (n:=1) p t first (by omega) hi hj h
  exact initial e r x y second (by omega) hi hj h L

end Rank2.OnlineFrame
