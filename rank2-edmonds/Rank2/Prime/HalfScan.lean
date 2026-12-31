import Rank2.Prime.SpreadScan

/-! A new interaction on the unmarked side is certified by the full-chart solver with one site reserved for the displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}

variable {r : Fin m}

def challenge (E : Supply d m) (i j k r : Fin m) : Task d m :=
  chain (pairs E) (chain (shape E) (chain (enrich E)
    (chain (spreadOnly E) (triangle E i j k r))))

theorem challenge_ok (ha : Available E T true) (hr : Ready g h z (shift W k t))
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (ht : Full W ∨ Half W)
    (hu : Unseen W i j k) (hn : Far W k r)
    (hs : Good W k t) (hd : Detect t (Pulse.linear W i j k) (Pulse.quad W i j k)) :
    Executes T g h 101 (challenge E i j k r) (z,shift W k t) (Check (shift W k t) 4 U) := by
  have hb := (hu.half hw ht).1
  have e := hs.newEdge hw hu hd
  apply then_check (L := 98) ((pairs_ok E hr (T := T)).imp
    (U := Check (shift W k t) 4 (Standard (shift W k t))) (fun _ h => h.more (by decide)))
  intro hz
  apply then_check (L := 84) ((shape_ok ha hr hz).imp
    (U := Check (shift W k t) 4 (Pattern (shift W k t) ∧ Lines (shift W k t))) (fun _ h => h.more (by decide)))
  intro hp
  have hf := full_of_pattern hw hg hb hz hs.kept hp.1 e hu.1
  have hp' := hs.kept.prime hb hw hz hg
  apply then_check (L := 63) ((enrich_ok ha hr hz hp' hf).imp
    (U := Check (shift W k t) 4 (Rich (shift W k t))) (fun _ h => h.more (by decide)))
  intro hr'
  apply then_check (L := 32) (spreadOnly_ok ha hr hr')
  intro hv
  obtain ⟨hc,hh⟩ := hu.triangle hw ht hs hz hn e
  exact triangle_ok ha hr hr' hv hc hh

def expose (E : Supply d m) (i j k r : Fin m) : Task d m :=
  travel E (exposeF .snd (.addr i) (.addr j) (.addr k)) 4 i j k (challenge E i j k r)

theorem expose_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (ht : Full W ∨ Half W) (hu : Unseen W i j k) (hn : Far W k r) :
    Executes T g h 105 (expose E i j k r) (z,W) (Check W 5 U) := by
  apply travel_ok (Y := fun _ => False) (L := 101) (n := 4)
    ha hr hw (exposeF_eq (A := WeightInput d m) .snd (.addr i) (.addr j) (.addr k) (z,W))
    _ (hu.bad hw) (by decide) (by decide)
  · intro t hs hd hr
    exact challenge_ok ha hr hw hg ht hu hn hs hd
  · intro t hs hd hh; exact hh.elim
  simp only [exposeF,Atomic.quadF,Atomic.linearF,Atomic.detF,Atomic.pathF,getH,getP,getQ,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap]; decide

def lockedF (Y : Code A (TableW m)) (i j : SelectV A m) :=
  either (opposite (.isZero (getGap Y i j))) (opposite (.isZero (getGap Y j i)))

theorem lockedF_ok {Y : Code A (TableW m)} {i j : SelectV A m} (hw : Standard (val Y x)) :
    val (lockedF Y i j) x = true ↔ Locked (val Y x) (val i x) (val j x) := by
  rw [lockedF,val_either,val_opposite,val_opposite,val_isZero,val_isZero,decide_eq_true_eq,
    decide_eq_true_eq,hw.locked_iff];rfl

def localOrMove (E : Supply d m) (i j k : Fin m) : TestRefs d m :=
  .cond (lockedF (row d m) (.addr i) (.addr j))
    (triple i j k)
    (address (.atIdx (non d m) k) (fun r => viaInput (expose E i j k r)) E.o)

theorem localOrMove_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (ht : Full W ∨ Half W) (hp : Anchors W p q)
    (hn : Far W i j) (e : Edge W i k) (f : Edge W j k)
    (hv : angle W i j k ≠ 0 ∨ first W i j k ≠ 0 ∨ third W i j k ≠ 0) :
    Executes T g h 107 (localOrMove E i j k) ((z,W),p,q) (Check W 5 U) := by
  apply Executes.branch (n := 106) (w := 512) (P := Locked W i j)
    (Atomic.test (refs_low hr p q) _ _) (by decide)
  · intro hd
    apply Executes.mono (n := 1) _ (by decide)
    apply three i j k (by decide)
    intro s hm hi hj hk
    have hs := hm.silent hw
    rcases hv with hv|hv|hv
    · exact hv (hs.angle_zero hi hj hk hn.2 e f)
    · exact hv (hs.first_zero hi hj hk hd)
    exact hv (hs.third_zero hi hj hk hd e (hw.back f))
  · intro hd
    apply dispatched (n := 105) (e := .atIdx (non d m) k) (refs_low hr p q) (i := p k) rfl
      (by simp only [non,Code.atIdx,cap];decide)
    apply useInput hr
    apply expose_ok ha hr hw hg ht _ (hp.off k)
    refine ⟨hn,e,f,hd,hv.resolve_left ?_⟩
    rw [hw.locked_iff,not_or,not_not,not_not] at hd
    simp [angle,hd]
  · simp only [lockedF,row,either,opposite,getGap,getP,getR,box,Code.get,Code.atIdx,Code.sub,cap]
    decide
  rw [lockedF,val_either,val_opposite,val_opposite,val_isZero,val_isZero,decide_eq_true_eq,
    decide_eq_true_eq,hw.locked_iff];rfl

end Scan

end Rank2.Prime
