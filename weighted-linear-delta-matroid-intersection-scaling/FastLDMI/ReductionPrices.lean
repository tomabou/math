import FastLDMI.ReductionTables

/-!
# Charged costs, penalty and recovery

All sums use a scalar accumulator. The constant weight 1 is supplied in one
fixed scalar slot so that the base arithmetic language need not introduce
any new weight primitive. No numerical datum in that slot varies by input.
-/
namespace FastLDMI.Reduction.Padding.Edit
open LDMI LDMI.Prog Finset
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1200000

variable {K V : Type} [Field K] [DecidableEq K] {m : Scale K ℚ}
variable [DecidableEq V] [Fintype V] {t i : ℕ}

def pairPrices (v : Range m V) : Prog m 1 200
    (fun P : Problem V K ℚ => pairPrice P) := by
  let e := arg m (Problem V K ℚ × V)
  let c := e.fst.cost
  let here := c.get v e.snd
  let other := c.get v (e.fst.frame.mate.get v e.snd)
  exact ((here.plus other).tab v).fit _ _

def included (v : Range m V) :
    Test m 1 220 (fun z : Finset V × Finset V => z.1 ⊆ z.2) := by
  let e := arg m ((Finset V × Finset V) × V)
  let test := (e.snd.mem v e.fst.fst).imp (e.snd.mem v e.fst.snd)
  refine ((test.all v).fit _ _).congr fun _ => ?_
  exact ⟨fun h _ => h _, fun h _ a => h a⟩

namespace Shape
variable (w : Shape m V t i)

def priceArray (u : ℚ) (P : Problem V K ℚ) (j : Fin i) : ℚ :=
  if w.labels j ∈ reps (rank w.vertex) P.f then -pairPrice P (w.labels j)
  else u + total (rank w.vertex) P

omit [Fintype V] in
theorem prices_one (P : Problem V K ℚ) :
    w.priceArray 1 P = costs w.labels (rank w.vertex) P := rfl

def priceProg : Prog m 2 2500
    (fun z : ℚ × Problem V K ℚ => w.priceArray z.1 z.2) := by
  let Γ := ℚ × Problem V K ℚ
  let v := w.vertex
  let p := arg m Γ
  let mark := p.snd.frame.seq (representatives v)
  let c := p.snd.seq (pairPrices v)
  let tables := p.fst.pair (mark.pair (c.pair (w.labelMap Γ)))
  let T := ℚ × Finset V × (V → ℚ) × (Fin i → V)
  let q := arg m T
  let e := arg m (T × V)
  let sum := (e.fst.snd.snd.fst.get v e.snd).sumOn v q.snd.fst
  let penal := q.fst.plus sum
  let z := arg m ((T × ℚ) × Fin i)
  let r := z.fst.fst.snd
  let j := r.snd.snd.get w.label z.snd
  let cell := (j.mem v r.fst).ite (r.snd.fst.get v j).opp z.fst.snd
  exact (tables.seq (penal.put (cell.tab w.label))).fit _ _

/-- Compute the number of physical axes plus one by scalar summation.
This supplies the size parameter of the scaling code as another weight. -/
def dimension {t i : ℕ} (u : ℚ) : ℚ :=
  u + ∑ _ : Axes (Fin t) (Fin i), u

def measure : Prog m 1 200
    (fun z : ℚ × Problem V K ℚ => dimension (t := t) (i := i) z.1) := by
  let Γ := ℚ × Problem V K ℚ
  let q := (arg m Γ).fst
  exact (q.plus ((q.up _).sumAll w.whole)).fit _ _

/-- Keep a reference to the input frame for decoding. -/
def prepare : Prog m 2 8200
    (fun z : ℚ × Problem V K ℚ => (z.2.f,
      physical w.terms w.labels (rank w.vertex) (rank w.dual) z.2,
      dimension (t := t) (i := i) z.1, w.priceArray z.1 z.2)) := by
  let e := arg m (ℚ × Problem V K ℚ)
  exact (e.snd.frame.pair ((e.snd.seq w.matrix).pair (w.measure.pair w.priceProg))).fit _ _

def postprocess : Prog m 2 3600
    (fun z : Frame V × Finset (Fin i) =>
      decode (rank w.vertex) z.1 (z.2.image w.labels)) := by
  let Γ := Frame V × Finset (Fin i)
  let v := w.vertex
  let p := arg m Γ
  let mark := p.fst.seq (representatives v)
  let d := p.snd.image w.label v (w.labelMap Γ)
  let tables := (d.pair mark).pair p.fst.mate
  let T := (Finset V × Finset V) × (V → V)
  let e := arg m T
  let good := e.fst.observe (included v)
  let keep := e.fst.snd.diff v e.fst.fst
  let partners := keep.image v v e.snd
  let chosen := keep.union v partners
  let out := good.ite chosen.yes (no m T (Finset V))
  exact (tables.seq out).fit _ _

def mask (y : Fin i → Bool) := univ.filter (fun j => y j = true)

/-- Turn the output bits into the concrete membership mask read by the
decoder. Even this change of representation is charged a full scan. -/
def finish : Prog m 2 3800
    (fun z : Frame V × (Fin i → Bool) =>
      decode (rank w.vertex) z.1 ((mask z.2).image w.labels)) := by
  let Γ := Frame V × (Fin i → Bool)
  let p := arg m Γ
  let e := arg m (Γ × Fin i)
  let bits := (e.fst.snd.get w.label e.snd).test.collect w.label
  exact ((p.fst.pair bits).seq w.postprocess).fit _ _

end Shape
end FastLDMI.Reduction.Padding.Edit
