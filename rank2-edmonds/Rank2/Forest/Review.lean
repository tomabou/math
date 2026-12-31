import Rank2.Forest.SelfScan
import Rank2.Forest.Shaped
import Rank2.Forest.Bond

/-!
# Checking all newly formed candidates
Only available components require a numerical test. Control data
for an unavailable component is empty. Every remaining failed test
is paid for using the number of unmatched new trees.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit Run
open scoped Classical

variable {m p w h : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {Y : Memory m p} {J : Journal Y}
    {P : Draft J} {H : Shape J}
    {C : Mid m K} {R : EntryTable m p K} {v z : Probe p K}
    {r : Bank A (Line m) I} {e : I → Fin p}
    {q : Reader A (Key m (Channel p) Unit)}

abbrev Review (P : Draft J) := ∀ i : P.Nodes, Challenge (P.shape i) p

abbrev Families (A : Wire) (P : Draft J) := P.Nodes → Bank A (Line m) Unit

def Reviewed (P : Draft J) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K)
    (F : P.Review) :=
  ∀ i, (P.available i → (F i).Valid C R v) ∧ (¬P.available i → F i = .pass)

def review (H : Shape J) (q : Reader A (Key m (Channel p) Unit)) (e : I → Fin p)
    (r : Bank A (Line m) I) (f : Families A H.draft) : Select A H.draft.Review :=
  Flow.collect fun i =>
    if H.draft.openForTests i then
      Challenge.examine (H.draft.legal.graph.partition.inside i) (H.draft.tree i)
        H.spot q e r (f i)
    else .label .pass

def Suitable (P : Draft J) (g : Gauge K) (h : ℕ) (f : Families A P)
    (x : A K) (R : EntryTable m p K) (e : I → Fin p) :=
  ∀ i, P.available i → ∃ u : Probe p K, Delivers g (f i) x (R*u) 4 h ∧
    Live (P.shape i) (R*u) ∧ RankPanel (P.shape i) R (R*u) e

theorem reviewed {f : Families A H.draft}
    (hh : Ready H C R v) (hq : Supplies g q x (Board.place C R v z).read w h)
    (hr : Delivers g r x (R.submatrix id e) 4 h) (hf : Suitable H.draft g h f x R e) :
    Selects g (review H q e r f) x (H.draft.Reviewed C R v)
      (m*Challenge.bill (Fintype.card I) w) (peak h) := by
  let P := H.draft
  let V := fun i : P.Nodes => count (P.shape i)*Challenge.bill (Fintype.card I) w
  have ht : (∑ i,V i) ≤ m*Challenge.bill (Fintype.card I) w := by
    unfold V
    rw [←Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (total_count_le P.shape P.legal.graph.partition.apart)
  unfold review
  refine (Selects.collect (v := V) (U := fun i t => (P.available i → Challenge.Valid C R v t) ∧
    (¬P.available i → t = .pass)) ?_).weaken ht le_rfl
  intro i
  split
  · next ho =>
    have hi := H.draft.tests_iff i |>.mp ho
    obtain ⟨u,hu,hl,hp⟩ := hf i hi
    have hl' : Live (P.shape i) (R*v) :=
      fun j hj => hh.correct.live _ (P.legal.graph.partition.inside i j hj)
    exact (Challenge.examined (P.tree i) hq hh.persistent hl' hu hr hl hp).change
      fun t ht => ⟨fun _ => ht,fun h => (h hi).elim⟩
  · next hi =>
    exact Selects.label ⟨fun h => (hi ((H.draft.tests_iff i).mpr h)).elim,fun _ => rfl⟩

variable {F : P.Review}

def failures (F : P.Review) := Finset.univ.filter fun i => (F i).failed

def judged (F : P.Review) (f : P.Nodes → Option (Fin p)) : P.Report :=
  fun i => (F i).close (f i)

def answers (F : P.Review) (R : EntryTable m p K) (f : P.Nodes → Option (Fin p)) :=
  ∀ i, (F i).Has R (f i)


omit [DecidableEq K] in
theorem Reviewed.complete {f : P.Nodes → Option (Fin p)}
    (hf : P.Reviewed C R v F) (ha : answers F R f) :
    P.Screened C R v (judged F f) := by
  constructor
  · intro i hi
    rw [ok,judged,(ha i).closed,Bool.not_eq_true']
    exact ((hf i).1 hi).exact
  · intro i hi s he
    exact ((hf i).1 hi).completed (ha i) he

end Rank2.Forest.Draft
