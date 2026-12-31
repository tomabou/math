import Rank2.Internal.FlagTests

/-! One pass through the flags either certifies all live pairs or
finds an offending pair. If the latter pair passes all modified
principal calls, the representative exchange theorem gives a
contradiction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean)
open Bag (Live)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f p : Fin m → Fin m} {σ : Fin n → Fin m} {r : Directory m}

def confirm (q : Pool d m) (x : Fin m × Fin m) : Inspect (Readout d m) m :=
  .seq (.pair .fst (.pair (.addr x.1) (.addr x.2))) (three q)

def pairScan (q : Pool d m) : Inspect (Readout d m) m :=
  Frag.seek (fun x => .seq .snd (FlagTests.fault x)) (confirm q) (noWitness m)

def pairW (m w : ℕ) := m*m*35+(2+threeW m w+(1+m*3))
def pairH (P : ℕ[X]) (m h d : ℕ) := max 12 (max h (shiftH P m h d))

theorem pairScan_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (hf : Frame (Rect.normal a C b) f σ)
    (hv : Pulse.Rigid (clean (view (Rect.normal a C b) σ)))
    (hp : Pivots (Rect.normal a C b) f p)
    (hq : Library q w P) :
    Checks g (pairScan q) (output z a C b r f p) a C b (Pairs (Rect.normal a C b) f p)
      (pairW m w) (pairH P m h d) := by
  let W := Rect.normal a C b
  let D := output z a C b r f p
  have hs := Peek.snd (A := Booklet d m) (B := Flags m)
    g (booklet z a C b r f) (flags W f p)
  have hx := Cost.fst (D := Flags m) (hi.booklet r f) (flags W f p)
  have he (x : Fin m × Fin m) :
      Tests g (.seq .snd (FlagTests.fault x)) D
        (Live (Edge W) f x.2 ∧ Bad W f p true x.1 x.2) 34 (pairH P m h d) := by
    obtain ⟨v,hc,he⟩ := FlagTests.fault_ok g W f p x
    exact ⟨v,(hc.pull hs).weaken le_rfl (le_max_left ..),he⟩
  unfold pairScan pairW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Checks.seek he ?_ ?_
  · rintro ⟨u,t⟩ ⟨ht,hne,hu,hbad⟩
    have hy := hx.pair ((Cost.addr g (A := Readout d m) D u).pair (Cost.addr g (A := Readout d m) D t))
    refine ((Checks.seq hy (three_ok hi hr hf hv (hu rfl) ht hq)).imp ?_).weaken
      (by omega) (by unfold pairH; omega)
    intro h
    exact (hbad (h.live hf (hu rfl) ht hne (hp _).1 (hp.edge hf.part _)
      (alternates hi.pairwise hi.active))).elim
  · intro hn
    refine (Checks.pass g _ ?_).weaken (Nat.le_add_left ..) (by unfold pairH; omega)
    intro u t hne hu ht
    exact by_contra fun e => hn (u,t) ⟨ht,hne,fun _ => hu,e⟩

def principal (q : Pool d m) : Inspect (Readout d m) m :=
  .seq (.seq .fst .fst) (invoke q)

def verify (q : Pool d m) : Inspect (Readout d m) m :=
  chain (principal q) (pairScan q)

def verifyW (m w : ℕ) := invokeW m w + (1+pairW m w)
def verifyH (P : ℕ[X]) (m h d : ℕ) := max (subH P m h d) (pairH P m h d)

theorem verify_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (hf : Frame (Rect.normal a C b) f σ)
    (hm : Marked (view (Rect.normal a C b) σ))
    (hp : Pivots (Rect.normal a C b) f p)
    (hq : Library q w P) :
    Checks g (verify q) (output z a C b r f p) a C b
      (Pulse.Rigid (clean (view (Rect.normal a C b) σ)) ∧ Pairs (Rect.normal a C b) f p)
      (verifyW m w) (verifyH P m h d) := by
  have hx := Peek.fst (A := Booklet d m) (B := Flags m)
    g (booklet z a C b r f) (flags (Rect.normal a C b) f p)
  have hv := ((invoke_ok hi hr hf.prime hq).pull hx.left).imp (hf.rigid hm)
  exact hv.both fun h => pairScan_ok hi hr hf h hp hq

end Rank2.Internal.Sack
