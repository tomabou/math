import Rank2.Internal.VerifyBag
import Rank2.Internal.LocateBreak
import Rank2.Internal.SackRecover

/-! The address record of a failed cut test. Its six slots need
not be distinct. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean)
open Bag (Live)

abbrev Obstruction (d m : ℕ) := Both (Readout d m) (Quad m)
abbrev Sites (m : ℕ) := Table (Fin 6) (AddrV m)
abbrev Probe (d m : ℕ) := Both (Docket d m) (Sites m)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f p : Fin m → Fin m} {σ : Fin n → Fin m} {r : Directory m}
    {u t k l : Fin m} {s : Fin 6 → Fin m}

def places (f p : Fin m → Fin m) (u t k l : Fin m) : Fin 6 → Fin m :=
  ![p (f t),f t,u,t,k,l]

def record (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (r : Directory m) (f p : Fin m → Fin m) (u t k l : Fin m) : Obstruction d m K :=
  (output z a C b r f p,(u,t),k,l)

def probe (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) : Probe d m K :=
  (Docket.data z a C b,s)

def entries (d m : ℕ) : Fin 6 → SiteAddr (Obstruction d m) m :=
  let h : Code (Obstruction d m) (Flags m) := .seq .fst .snd
  let f := (h.seq .fst).seq .snd
  let p := ((h.seq .snd).seq .fst).seq .snd
  let t : SiteAddr (Obstruction d m) m := .seq (.seq .snd .fst) .snd
  ![p.read (f.read t),f.read t,.seq (.seq .snd .fst) .fst,t,
    .seq (.seq .snd .snd) .fst,.seq (.seq .snd .snd) .snd]

def capture (d m : ℕ) : Code (Obstruction d m) (Probe d m) :=
  .pair (.seq (.seq (.seq .fst .fst) .fst) .fst) (.tab (entries d m))

theorem capture_ok (hi : Setup g h z a C b) (r : Directory m) (f p : Fin m → Fin m)
    (u t k l : Fin m) :
    Cost g (capture d m) (record z a C b r f p u t k l)
      (probe z a C b (places f p u t k l)) 24 h := by
  have hl := Peek.fst (A := Readout d m) (B := Quad m)
    g (output z a C b r f p) ((u,t),k,l)
  have hr := Peek.snd (A := Readout d m) (B := Quad m)
    g (output z a C b r f p) ((u,t),k,l)
  have hf := hl.right.left.right.cost (low_track g f)
  have hp := hl.right.right.left.right.cost (low_track g p)
  have ht := hr.left.right.cost (h := 0) trivial
  have hs (i : Fin 6) : Cost g (entries d m i) (record z a C b r f p u t k l)
      (places f p u t k l i) 2 0 := by
    fin_cases i
    · exact hp.read (hf.read ht)
    · exact (hf.read ht).weaken (by decide) le_rfl
    · exact (hr.left.left.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact ht.weaken (by decide) le_rfl
    · exact (hr.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact (hr.right.right.cost (h := 0) trivial).weaken (by decide) le_rfl
  have he := Cost.table (B := AddrV m) (v := places f p u t k l) hs
  rw [Fintype.card_fin] at he
  exact ((hl.left.left.left.cost hi.low).pair he).weaken (by decide) (by simp)

def onProbe (d m : ℕ) (i : Fin 6) : SiteAddr (Probe d m) m := .atIdx .snd i

def restrictSix (hd : 6 ≤ d) (m : ℕ) : Inspect (Probe d m) m :=
  .cond (Docket.detect .fst (onProbe d m) hd)
    (Docket.give .fst (onProbe d m) hd) (noWitness m)

def sixW (m : ℕ) := Read.detectW 6 42 + (1+(Read.produceW m 6 42+(1+m*3)))
def sixH (h : ℕ) := max (Read.detectH 6 h) (max (Read.produceH 6 h) 2)

theorem restrictSix_ok (hi : Setup g h z a C b) (hd : 6 ≤ d) (s : Fin 6 → Fin m) :
    Checks g (restrictSix hd m) (probe z a C b s) a C b
      (Vanishes a C b (included (Set.range s)) 0) (sixW m) (sixH h) := by
  have hv : Docket.Valid g h (.fst : Code (Probe d m) _) (probe z a C b s) z a C b :=
    ⟨Peek.fst ..,hi.low,hi.inj⟩
  have ht := Cost.snd (A := Docket d m) (B := Sites m) (y := s)
    (g := g) (h := 0) (Docket.data z a C b) (fun _ => trivial)
  have hs : Addresses g (onProbe d m) (probe z a C b s) s :=
    fun i => (ht.get i).weaken (by decide) le_rfl
  have hc : Bundle.Covers s (included (Set.range s)) := fun _ => mem_included _ _
  unfold restrictSix sixW sixH
  refine Checks.cond (hv.detect_ok hd hs hc) ?_ ?_
  · intro e
    refine ((Checks.answer (hv.give_ok hd hs hc e)).imp ?_).weaken
      (Nat.le_add_right ..) (le_max_left ..)
    intro he
    exact he.mono (fun i => Bool.le_true _) 0
  · exact fun e => (Checks.pass g _ (not_not.mp e)).weaken (Nat.le_add_left ..) (le_max_right ..)

def recoverMinor (hd : 6 ≤ d) (m : ℕ) : Inspect (Obstruction d m) m :=
  .seq (capture d m) (restrictSix hd m)

theorem recoverMinor_ok (hi : Setup g h z a C b) (hd : 6 ≤ d)
    (hf : Frame (Rect.normal a C b) f σ) (hp : Pivots (Rect.normal a C b) f p)
    (hb : Break (Rect.normal a C b) f p u t k l) (he : Expose.Reveal) (r : Directory m) :
    Checks g (recoverMinor hd m) (record z a C b r f p u t k l) a C b
      (Expose.Minor a C b (p (f t)) (f t) u t k l) (24+sixW m) (max h (sixH h)) := by
  have hv (i : Fin 6) : included (Set.range (places f p u t k l)) (places f p u t k l i) = true :=
    (mem_included ..).mpr ⟨i,rfl⟩
  exact (Checks.seq (capture_ok hi r f p u t k l) (restrictSix_ok hi hd _)).imp
    (fun hz => hb.reveal hf hp he hi.pairwise hi.active hz (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (hv 5))

end Rank2.Internal.Sack
