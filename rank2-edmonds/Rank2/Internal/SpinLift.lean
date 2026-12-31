import Rank2.Internal.SpinApply
import Rank2.Internal.SpinSmall

/-! A generic paid continuation for an individual sampled surface.
The side input can carry either the old representative list or the
complete reclassified bag. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Surface

abbrev Case (E : Wire) (d m : ℕ) := Both (Both (Point d) E) (Change m)
abbrev Visit (E : Wire) (d m : ℕ) := Both (Docket d m) E

variable {m d h w j : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v t : K}
    {c : Fin samples → K} {X : Fin m → K} {M : Surface m K} {P : Prop}
    {E A : Wire} {x : A K} {Y : E K} {q : Inspect (Visit E d m) m}
    {U : Code A (Buffer d m)} {V : Code A E}

def localSolve (q : Inspect (Visit E d m) m) : Inspect (Case E d m) m :=
  translate (.seq .snd .fst) (.seq .snd .snd)
    (.seq (.pair (refresh (.seq .fst .fst) (.seq .snd .snd)) (.seq .fst .snd)) q)

def localW (m w : ℕ) := translateW m (refreshW m + w)
def localH (h j : ℕ) := translateH h (max (cellsH h) j)

theorem local_ok (hr : Reached a C b X M) (hz : Stage.Alphabet g h z) (hh : 2 ≤ h)
    (hm : Low g h (Change m) (X,M)) (hy : Low g 0 E Y)
    (hq : Docket.Valid g (cellsH h) .arg (Docket.data z M.lhs M.mid M.rhs) z M.lhs M.mid M.rhs →
      Checks g q (Docket.data z M.lhs M.mid M.rhs,Y) M.lhs M.mid M.rhs P w j) :
    Checks g (localSolve q) ((z,Y),X,M) a C b P (localW m w) (localH h j) := by
  obtain ⟨S,hr,rfl⟩ := hr
  let M := Surface.point a C S b
  have hs := Peek.snd (A := Both (Point d) E) (B := Change m) g (z,Y) (X,M)
  have ht := Peek.fst (A := Both (Point d) E) (B := Change m) g (z,Y) (X,M)
  have hu := hs.left.cost (h := h) hm.1
  have hf := hs.right.cost (h := h) hm.2
  have he := refresh_ok (ht.left.cost (h := h) hz.2) hf hz.1 hh
  have hv := hq ⟨Peek.arg ..,he.low,hz.1⟩
  have hb := he.pair (ht.right.cost hy)
  rw [Nat.max_zero] at hb
  exact (translate_ok hu hr hf (fun _ => Checks.seq hb hv)).imp And.right

def packet (U : Code A (Buffer d m)) (V : Code A E) (o : Fin m) (e : Fin samples)
    (B : Bool) : Code A (Case E d m) :=
  .pair (.pair (.seq U (letters d m)) V) (.seq U (changeF d o e B))

def testAt (U : Code A (Buffer d m)) (V : Code A E) (o : Fin m) (e : Fin samples)
    (B : Bool) (q : Inspect (Visit E d m) m) : Inspect A m :=
  .seq (packet U V o e B) (localSolve q)

def testW (m w : ℕ) (B : Bool) := changeW m B + localW m w
def testH (h j : ℕ) (B : Bool) := max (changeH h B) (localH (changeH h B) j)
def raisedH (h : ℕ) (B : Bool) := cellsH (changeH h B)

theorem le_change (h : ℕ) (B : Bool) : h ≤ changeH h B :=
  (le_max_left ..).trans (le_max_right ..)

theorem le_raised (h : ℕ) (B : Bool) : h ≤ raisedH h B :=
  (le_change ..).trans (le_max_left ..)

theorem test_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c)
    (hU : Peek g U x (basis z a C b s r u v,c)) (hV : Cost g V x Y 0 0)
    (o : Fin m) (e : Fin samples) (B : Bool)
    (hq : let M := turn (initial a C b) s u v (c e) B
          Docket.Valid g (raisedH h B) .arg (Docket.data z M.lhs M.mid M.rhs) z M.lhs M.mid M.rhs →
          Checks g q (Docket.data z M.lhs M.mid M.rhs,Y) M.lhs M.mid M.rhs P w j) :
    Checks g (testAt U V o e B q) x a C b P (testW m w B) (testH h j B) := by
  let y := basis z a C b s r u v
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g y c
  have hz := hp.left.left.left.left.left.left.cost (h := h) hi.low.1.1.1
  have hh := change_ok hi hv s r hc.low o e B
  have hk := ((hz.pull hU).pair hV).pair (hh.pull hU)
  rw [Nat.max_zero,max_eq_right (le_change h B),zero_add,zero_add] at hk
  have ha : Stage.Alphabet g (changeH h B) z := ⟨hi.inj,hz.low.mono (le_change h B)⟩
  exact Checks.seq hk (local_ok ((hc.good e).clear.reached B) ha
    (hi.bound.trans (le_change h B)) hh.low hV.low hq)

end Rank2.Internal.Sack.Spin

