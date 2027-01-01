import FastLDMI.ReductionComplete
import LDMI.SumCode
import Mathlib.Data.List.NodupEquivFin

/-!
# Charged order tables and vertex renumbering

Enumerations here always come from the finite scan ranges of Matoya's
language. The inverse permutation is computed by comparing scalar ranks,
so quantifying over an arbitrary bijection is unnecessary in the program.
-/

namespace FastLDMI.Reduction.Padding.Edit
open LDMI LDMI.Prog Finset Sum
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1200000

variable {V K Γ U : Type} {t i : ℕ} [Field K] [DecidableEq K] {m : Scale K ℚ}

structure Shape (m : Scale K ℚ) (V : Type) (t i : ℕ) where
  vertex : Range m V
  dual : Range m (V ⊕ V)
  both : Range m (V ⊕ (V ⊕ V))
  extended : Range m ((V ⊕ V) ⊕ (V ⊕ V))
  terminal : Range m (Fin t)
  label : Range m (Fin i)
  whole : Range m (Axes (Fin t) (Fin i))
  eqLabel : vertex.axis.len = i
  eqTerm : dual.axis.len = t
  seed : V
  first : (Γ : Type) → Prog m 0 40 (fun _ : Γ => seed)

variable [DecidableEq V]

def rank (r : Range m V) (a : V) : ℕ := r.axis.indices.idxOf a

omit [Field K] [DecidableEq K] in
theorem rank_inj (r : Range m V) : Function.Injective (rank r) :=
  fun a _ h => (List.idxOf_inj (r.axis.contains a)).mp h

def enum (r : Range m V) (h : r.axis.len = i) : Fin i ≃ V :=
  (finCongr h.symm).trans (List.Nodup.getEquivOfForallMemList
    r.axis.indices r.axis.nodup r.axis.contains)

omit [Field K] [DecidableEq K] in
theorem rank_enum (r : Range m V) (h : r.axis.len = i) (j : Fin i) :
    rank r (enum r h j) = j.val := by
  exact r.axis.nodup.idxOf_getElem j.val (show j.val < r.axis.len from h.symm ▸ j.isLt)

def ranks (r : Range m V) (Γ : Type) :
    Prog m 2 200 (fun _ : Γ => rank r) :=
  (((last m Γ V).idxOf r).tab r).fit _ _

/-- Searching a supplied rank table costs one scan per inverse entry. -/
def enumerate [Fintype V] (r : Range m V) (s : Range m (Fin i)) (h : r.axis.len = i)
    {x : V} {c : ℕ} (seed : Prog m 0 c (fun _ : Γ => x)) :
    Prog m 2 (500+c) (fun _ : Γ => (fun j => enum r h j)) := by
  let T := (V → ℕ) × V
  let z := arg m ((T × Fin i) × V)
  let test := (z.fst.fst.fst.get r z.snd).eqN z.fst.snd.val
  let p := test.select r (arg m (T × Fin i)).fst.snd
  let out := ((ranks r Γ).pair seed).seq (p.tab s)
  refine (out.fit _ _ (by decide) (by omega)).congr fun _ => ?_
  funext j
  apply rank_inj r
  rw [rank_enum]
  exact r.sweep.selected (p := fun a => rank r a = j.val) x ⟨_, rank_enum r h j⟩

/-- Select representatives by comparing two scalar enumeration ranks. -/
def representatives (r : Range m V) :
    Prog m 2 650 (fun f : Frame V => reps (rank r) f) := by
  let z := arg m (Frame V × V)
  let mate := z.fst.mate.get r z.snd
  let isFirst := (z.snd.idxOf r).ltN (mate.idxOf r)
  let mark := (z.snd.mem r z.fst.real).and isFirst
  exact (mark.mask r (S := fun f => reps (rank r) f) (fun f j =>
    (mem_reps (o := rank r) (f := f) (i := j)).symm)).fit _ _

def sources (r : Range m V) (w : Range m (V ⊕ V)) :
    Prog m 2 1100 (fun f : Frame V => src (rank r) f) := by
  let T := (Frame V × Finset V) × (V ⊕ V)
  let z := arg m (T × V)
  let p := z.snd.mem r z.fst.fst.snd
  let q := z.snd.mem r z.fst.fst.fst.req
  let l := (p.or q).ite (z.snd.left (V ⊕ V)) ((z.snd.left V).right V)
  let j := z.fst.fst.fst.mate.get r z.snd
  let h := p.ite (j.left (V ⊕ V)) ((z.snd.right V).right V)
  let body := (arg m T).snd.casesSum l h
  refine (((representatives r).put (body.tab w)).fit _ _).congr fun f => ?_
  funext i
  cases i <;> simp only [src, mem_union, Sum.elim]

def staircase (v : Range m V) (Γ : Type) :
    Prog m 2 600 (fun _ : Γ => stair (K := K) (rank v)) := by
  let z := arg m (((Γ × (V → ℕ)) × V) × V)
  let i := z.fst.fst.snd.get v z.fst.snd
  let j := z.fst.fst.snd.get v z.snd
  let a := Prog.one m (((Γ × (V → ℕ)) × V) × V)
  let body := (i.ltN j).ite a ((j.ltN i).ite a.neg (Prog.zero m _))
  exact ((ranks v Γ).put ((body.tab v).tab v)).fit _ _

def relabel (v : Range m V) (w : Range m U) :
    Prog m 2 180 (fun z : Mat V K × (U → V) => fun i j => z.1 (z.2 i) (z.2 j)) := by
  let z := arg m (((Mat V K × (U → V)) × U) × U)
  let r := z.fst.fst.snd
  let body := z.fst.fst.fst.cell v (r.get w z.fst.snd) (r.get w z.snd)
  exact ((body.tab w).tab w).fit _ _

def leaves (v : Range m V) (w : Range m (V ⊕ V)) :
    Prog m 2 500 (fun A : Mat V K => attach A) := by
  let T := (Mat V K × (V ⊕ V)) × (V ⊕ V)
  let z := arg m ((T × V) × V)
  let l := z.fst.fst.fst.fst.cell v z.fst.snd z.snd
  let eq := z.fst.snd.eqI v z.snd
  let one := Prog.one m ((T × V) × V)
  let zero := Prog.zero m ((T × V) × V)
  let side := (arg m (T × V)).fst.snd
  let a := side.casesSum l (eq.ite one zero)
  let b := side.casesSum (eq.ite one.neg zero) zero
  let body := (arg m T).fst.snd.casesSum a b
  refine (((body.tab w).tab w).fit _ _).congr fun _ => ?_
  funext i j
  cases i <;> cases j <;> rfl

namespace Shape
variable (w : Shape m V t i)

def labels := enum w.vertex w.eqLabel
def terms := enum w.dual w.eqTerm

variable [Fintype V]

def labelMap (Γ : Type) : Prog m 2 540 (fun _ : Γ => fun j => w.labels j) :=
  enumerate w.vertex w.label w.eqLabel (w.first Γ)

def termMap (Γ : Type) : Prog m 2 550 (fun _ : Γ => fun j => w.terms j) :=
  (enumerate w.dual w.terminal w.eqTerm ((w.first Γ).left V)).fit _ _

def routing (Γ : Type) : Prog m 2 1400
    (fun _ : Γ => fun j => routes w.terms w.labels j) := by
  let T := ((Fin t → V ⊕ V) × (Fin i → V)) × Axes (Fin t) (Fin i)
  let a := arg m (T × Fin t)
  let b := arg m ((T × (Fin i ⊕ Fin i)) × Fin i)
  let tcell := a.fst.fst.fst.get w.terminal a.snd
  let icell := b.fst.fst.fst.snd.get w.label b.snd
  let inner := (arg m (T × (Fin i ⊕ Fin i))).snd.casesSum
    ((icell.left V).right (V ⊕ V)) ((icell.right V).right (V ⊕ V))
  let body := (arg m T).snd.casesSum (tcell.left (V ⊕ V)) inner
  let tables := (w.termMap Γ).pair (w.labelMap Γ)
  refine ((tables.seq (body.tab w.whole)).fit _ _).congr fun _ => ?_
  funext i
  rcases i with _ | (_|_) <;> rfl

def padded : Prog m 2 2700
    (fun P : Problem V K ℚ => pad (rank w.vertex) (rank w.dual) P) := by
  let Γ := Problem V K ℚ
  let p := arg m Γ
  let blocks := (p.origin.pair (staircase w.dual Γ)).seq
    (LDMI.Compile.blockSum w.vertex w.dual w.both)
  let indices := p.frame.seq (sources w.vertex w.dual)
  exact ((blocks.pair indices).seq (relabel w.both w.dual)).fit _ _

def matrix : Prog m 2 5000
    (fun P : Problem V K ℚ => physical w.terms w.labels (rank w.vertex) (rank w.dual) P) := by
  let A := w.padded.seq (leaves w.dual w.extended)
  let indices := w.routing (Problem V K ℚ)
  exact ((A.pair indices).seq (relabel w.extended w.whole)).fit _ _

end Shape
end FastLDMI.Reduction.Padding.Edit
