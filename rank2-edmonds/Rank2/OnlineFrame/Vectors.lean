import Rank2.OnlineFrame.Arithmetic
import Rank2.Forest.FrameCode

/-! Label-controlled accesses inspect only the requested row. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

@[macro_inline] def nz {u : Code A Scalar} (p : EC u c a) (h : a+1 ≤ c) :
    EC (Branch.nz u) c 0 :=
  .cond (.isZero p h) (fun _ => .flag false (by omega)) (fun _ => .flag true (by omega))
    (by omega)

@[macro_inline] def induced {u : Bank A Unit J} (z : ∀ i j, EC (u i j) c a)
    (h : 0 < c) (L : Labels I J) (x : Unit) (i : I) :
    EC (inducedCode L u x i) c a := by
  unfold inducedCode
  cases L i with
  | inl j => exact z () j
  | inr k => exact (EC.lit false h).mono le_rfl (Nat.zero_le _)

variable [DecidableEq I]

@[macro_inline] def special (h : 0 < c) (i : I) (x : Unit) (j : I) :
    EC (specialCode (A:=A) i x j) c 0 := by
  unfold specialCode
  split
  · exact .lit true h
  exact .lit false h

@[macro_inline] def avoid {v : Bank A Unit I} (e : ∀ i j, EC (v i j) c a)
    (h : a+1 ≤ c) (i : I) (x : Unit) (j : I) :
    EC (avoidCode v i x j) c 0 :=
  .sub (e x j) (.mul (e () i) (special (by omega) i () j) h) h

@[macro_inline] def vector {m : Bank A I J} (e : ∀ i j, EC (m i j) c a)
    (h : 0 < c) (t : J ⊕ I) (i : I) (x : Unit) : EC (vectorCode m t i x) c a := by
  cases t with
  | inl j => exact e i j
  | inr k => exact (special h k () i).mono le_rfl (Nat.zero_le _)

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]

@[macro_inline] def exchange {m : Bank A I J} {R : Input A I J}
    (e : ∀ i j, EC (m i j) c a) (r : Inputs R c b) (hc : 2*a+b+256 ≤ c)
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) (i : I) (t : J ⊕ I) :
    EC (exchangeCode m R L i t) c 171 :=
  next (u:=diffCode m L i t) (v:=specialCode i) (w:=fun _ _ => .lit false) r
    (fun j x => EC.sub (vector e (by omega) t j x)
      (vector e (by omega) (L i) j x) (by omega))
    (special (by omega) i) (fun _ _ => EC.lit false (by omega)) (by omega) hi hj h

end Rank2.OnlineFrame
