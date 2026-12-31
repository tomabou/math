import Rank2.Internal.SpinBranch
import Rank2.Internal.SackSpeed

/-! The complete two-coordinate witness continuation. Calls on enlarged
bags are nonrecursive: one principal solve and direct boundary tests.
Both stages traverse only a fixed number of samples. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Polynomial Surface
open Rank2.Prime (Edge)

variable {m n d h w j : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r r' : Directory m} {u v : K} {o : Fin m}
    {c : Fin samples → K} {τ : Fin n → Fin m} {f : Fin m → Fin m}
    {q : Pool d m} {P Q : ℕ[X]} {F : Avoid d m}

def whole (q : Pool d m) : Inspect (Visit (Branch m) d m) m :=
  .seq (.pair (.pair .fst (.seq .snd .fst)) (.seq .snd .snd)) (single q)

theorem whole_ok {l : ℕ} {σ : Fin l → Fin m} (hi : Setup g h z a C b) (hr : Lists r σ)
    (hf : Frame (Rect.normal a C b) f σ) (hm : Marked (view (Rect.normal a C b) σ))
    (hq : Library q w P) :
    Checks g (whole q) (Docket.data z a C b,r,f) a C b (Passed (Rect.normal a C b) f σ)
      (singleW m w) (singleH P m h d) := by
  have hl := Peek.fst (A := Docket d m) (B := Branch m) g (Docket.data z a C b) (r,f)
  have hh := Peek.snd (A := Docket d m) (B := Branch m) g (Docket.data z a C b) (r,f)
  have hp := Code.pair_meets (Code.pair_meets hl hh.left) hh.right
  exact (single_ok hi hr hf hm hq).pull hp

def enlarged (o : Fin m) (q : Pool d m) (e : Fin samples) :
    Inspect (Both (Buffer d m) (Branch m)) m :=
  testAt .fst .snd o e true (whole q)

def enlargedW (m w : ℕ) := testW m (singleW m w) true
def enlargedH (P : ℕ[X]) (m h d : ℕ) := testH h (singleH P m (raisedH h true) d) true

theorem enlarged_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (r : Directory m)
    (hs : Survey (initial a C b) s u v c τ) (o : Fin m) (hq : Library q w P)
    (he : Organized (Edge (W (initial a C b))) (Edge (finalAt (initial a C b) s u v c lead)) τ (r',f)) :
    Checks g (everySample (enlarged o q)) ((basis z a C b s r u v,c),r',f) a C b
      False (everyW m (enlargedW m w)) (max 2 (enlargedH P m h d)) := by
  obtain ⟨hf,l,σ,hl,hj⟩ := he
  have hp := Peek.fst (A := Buffer d m) (B := Branch m) g (basis z a C b s r u v,c) (r',f)
  have he := Cost.snd (A := Buffer d m) (B := Branch m) (g := g) (h := 0) (y := (r',f))
    (basis z a C b s r u v,c) ⟨low_list g r',low_track g f⟩
  have ht (e : Fin samples) :
      Checks g (enlarged o q e) ((basis z a C b s r u v,c),r',f) a C b
        (Passed (finalAt (initial a C b) s u v c e) f σ) (enlargedW m w) (enlargedH P m h d) := by
    apply test_ok hi hv hc hp he
    intro M hM
    have hn := (hs.saved e).ready
    exact whole_ok ⟨hM.low,hi.bound.trans (le_raised ..),hi.inj,hn.localAt,hn.active⟩
      hl (hs.frame hf hj e) (hs.marked hf hj e) hq
  exact (every_ok ht).imp (hs.impossible hf hj)

def verify (o : Fin m) (q : Pool d m) : Inspect (Buffer d m) m :=
  .keep (branch d o) (everySample (enlarged o q))

def verifyW (m w : ℕ) := branchW m + everyW m (enlargedW m w)
def verifyH (P : ℕ[X]) (m h d : ℕ) := max (branchH h) (max 2 (enlargedH P m h d))

theorem verify_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (hr : Lists r τ)
    (hs : Survey (initial a C b) s u v c τ) (ho : o.val = 0) (hq : Library q w P) :
    Checks g (verify o q) (basis z a C b s r u v,c) a C b False
      (verifyW m w) (verifyH P m h d) := by
  obtain ⟨⟨r',f⟩,hp,he⟩ := branch_ok hi hv hc hr hs ho
  exact Checks.keep hp (enlarged_ok hi hv hc r hs o hq he)

def principalStage (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) : Inspect (Buffer d m) m :=
  chain (everySample (checkPair hd o q)) (verify o q)

def principalW (m w : ℕ) := everyW m (pairW m w) + (1 + verifyW m w)
def principalH (P : ℕ[X]) (m h d : ℕ) := max (max 2 (pairH P m h d)) (verifyH P m h d)

theorem principal_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (hr : Lists r τ) (he : Seed a C b s τ)
    (hy : Direction (initial a C b) s u v) (hd : 6 ≤ d) (ho : o.val = 0) (hq : Library q w P) :
    Checks g (principalStage hd o q) (basis z a C b s r u v,c) a C b False
      (principalW m w) (principalH P m h d) :=
  (every_ok (pair_ok hi hv hc hr he hd o hq)).next fun hs =>
    verify_ok hi hv hc hr ⟨ready hi,he,hy,hc.distinct,hc.good,hs⟩ ho hq

def solve (hd : 23 ≤ d) (o : Fin m) (q : Pool d m) (F : Avoid d m) : Inspect (Focus d m) m :=
  .keep (aim hd o) (.keep (sample F) (principalStage (le_trans (by decide) hd) o q))

def solveW (m w j : ℕ) := aimW + (sampleW m j + principalW m w)
def solveH (P Q : ℕ[X]) (m h d : ℕ) :=
  max (aimH h) (max (drawH Q m (aimH h)) (principalH P m (aimH h) d))

theorem solve_ok (hi : Setup g h z a C b) (hd : 23 ≤ d) (ho : o.val = 0)
    (hq : Library q w P) (hf : Fast.Avoids F j Q) :
    Focused g (solve hd o q F) z a C b (solveW m w j) (solveH P Q m h d) := by
  intro n s r τ hr he
  obtain ⟨⟨u,v⟩,hu,hy⟩ := aim_ok hi he hd o r
  have hs := hi.raise (show h ≤ aimH h from le_max_left ..)
  obtain ⟨c,hc,hb⟩ := sample_ok hs hu.low s r hf
  exact Checks.keep hu (Checks.keep hc (principal_ok hs hu.low hb hr he hy
    (le_trans (by decide) hd) ho hq))

end Rank2.Internal.Sack.Spin
