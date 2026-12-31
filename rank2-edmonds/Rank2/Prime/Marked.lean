import Rank2.Prime.SlopeScan

/-! Localizing nonzero responses on the two possible nontrivial patterns. -/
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
variable {μ : Fin m → ℕ}
open Voltage (radii radiusF)
variable {c : K}


def viaRefs (f : TestRefs d m) : TestTree d m := .seq .fst f

theorem useRefs {f : TestRefs d m} (hr : Ready g h z W)
    (hf : Executes T g h n f ((z,W),p,q) (Check W l U)) :
    Executes T g h n (viaRefs f) (((z,W),p,q),σ,τ) (Check W l U) :=
  Executes.via (Cost.fst (refs_low hr p q) _) hf

def even : Code A Flag := .isZero (.add (.lit true) (.lit true))

theorem even_ok (hx : Low g h A x) : Tests g even x ((2 : K) = 0) 16 (roof 16 h) := by
  apply Atomic.test hx
  · simp only [even,Code.add,cap]; decide
  rw [even,val_isZero,val_add,val_true,one_add_one_eq_two,decide_eq_true_eq]

def halfWitness (E : Supply d m) : TestRefs d m :=
  dispatch E.o (Code.seq .fst (E.weight .half)) (localOrMove E) (pass E.o)

theorem halfWitness_ok (ha : Available E T true) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (hs : Straight W) (hp : Anchors W p q)
    (hf : Half W) :
    Executes T g h 112 (halfWitness E) ((z,W),p,q) (Check W 5 (Shadow W)) := by
  have hh := ha.weighted hr hw hs (r := .half) hf
  apply dispatch_ok (n := 107) E.o (refs_low hr p q)
    (Executes.via (Cost.fst hr.input (B := WeightInput d m) (D := Refs m) (p,q)) hh)
  · rintro i j k ⟨hn,e,f,hb⟩
    exact localOrMove_ok ha (hr.raised T 1) hw hg (.inr hf) hp hn e f
      (Or.imp_right Or.inl hb)
  intro hn
  obtain ⟨ha,hf'⟩ := half_tested hw hs hn
  exact (accept _ (hf.shadow hw hg hs ha hf')).mono (by decide)

def byField (E : Supply d m) : TestTree d m :=
  .cond even (Voltage.witness E) (viaRefs (slopeWitness E))

theorem byField_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T true) (hr : Ready g h z W)
    (ho : Order W o σ τ μ) (hw : Rich W) (hp : Reduced W p q) (hs : Spread W) :
    Executes T g h 56 (byField E) (((z,W),p,q),σ,τ) (Check W 5 (Shadow W)) := by
  have hm := magnitude hh hw.prime hw.standard hw.full hw.straight.ext hw.angles hp.off (hp.on o)
  apply Executes.branch (n := 55) (even_ok (low_tree hr p q σ τ)) (by decide)
  · intro ht
    exact Voltage.witness_ok hh hc ha hr ht ho hw hp.toAnchors hm hs
  intro ht
  apply useRefs hr
  apply Executes.mono (n := 37) _ (by decide)
  apply (slopeWitness_ok ha hr hw hp hs).imp
  intro _ h
  exact h.imp (fun hl => shadow_odd hh hc hw.prime hw.standard ht hm hw.straight.ext hw.angles
    (sums_of hp hs) hl)

def fullWitness (E : Supply d m) : TestTree d m :=
  chain (viaRefs (viaInput (enrich E))) (chain (viaRefs (spread E)) (byField E))

theorem fullWitness_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T true) (hr : Ready g h z W)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hf : Full W) :
    Executes T g h 107 (fullWitness E) (((z,W),p,q),σ,τ) (Check W 5 (Shadow W)) := by
  apply then_check (L := 86) (useRefs hr (useInput hr ((enrich_ok ha hr hw hg hf).imp
    (U := Check W 5 (Rich W)) (fun _ h => h.more (by decide)))))
  intro h'
  apply then_check (L := 56) (useRefs hr ((spread_ok ha hr h' (p:=p) (fun i _ _ => hp.off i)).imp
    (U := Check W 5 (Spread W)) (fun _ h => h.more (by decide))))
  exact byField_ok hh hc ha hr ho h' hp

end Scan

end Rank2.Prime
