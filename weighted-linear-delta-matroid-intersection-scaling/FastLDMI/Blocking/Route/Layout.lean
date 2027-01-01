import FastLDMI.Blocking.Route.Ends
import FastLDMI.Blocking.Route.Pair
import FastLDMI.Arms.TF.Update

/-! Formal interface for the ordered list of transit positions.
The closing pair is kept separate from the aligned transit bands. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}


structure Layout (h : V → V) (B : Matrix V V K) (s : Finset V) (p r : V)
    (G : List (Band I V K)) (v : I → V → K) (d : I → Finset V) : Prop where
  clean : Clean h B s
  chain : March h B s (sites G) {p,r}
  pair : h r = h p
  ne : r ≠ p
  align : Aligned G
  ready : TF.Ready h B v d G

def Passes (B : Matrix V V K) (p r a b : V) (E : List (Arms.Slot V K)) :=
  value (B a) (B b) E (Star.unitVec K p) (Star.unitVec K r) ≠ 0

def Feasible (h : V → V) (B : Matrix V V K) (s : Finset V)
    (p r a b : V) (t : Finset V) :=
  t ⊆ s ∧ Whole h t ∧ {p,r} ⊆ t ∧ Reg B ({a,b} ∪ t)

def Peak (h : V → V) (B : Matrix V V K) (s : Finset V)
    (p r a b : V) (t : Finset V) :=
  Feasible h B s p r a b t ∧
  ∀ u, t ⊆ u → Feasible h B s p r a b u → t = u

namespace Layout
variable (z₀ : Layout h B s p r G v d)
include z₀

omit [Fintype I] in
theorem last : Packet h s {p,r} :=
  ⟨z₀.chain.sub,z₀.chain.whole z₀.clean.whole,insert_nonempty ..⟩

omit [Fintype I] in
theorem tape (e : Tape h B (sites G) q E) :
    Packet h s (q ∪ {p,r}) ∧
    (KernelTest B (q ∪ {p,r}) (B a) (B b) ↔ Passes B p r a b E) := by
  have u := z₀.last
  have l := end_pair z₀.clean (u.sub (by simp)) z₀.pair z₀.ne
  obtain ⟨k,j⟩ := e.correct z₀.chain z₀.clean
    (show Packet h {p,r} {p,r} from ⟨Subset.rfl,u.whole,u.nonempty⟩) l
  exact ⟨k,j.rep _ _⟩

omit [Fintype I] in
theorem real (ea : a ∉ s) (eb : b ∉ s) (en : b ≠ a)
    (e : Tape h B (sites G) q E) (o : Passes B p r a b E) :
    Feasible h B s p r a b (q ∪ {p,r}) := by
  obtain ⟨k,j⟩ := z₀.tape (a:=a) (b:=b) e
  exact ⟨k.sub,k.whole,subset_union_right,(start_pair (k.broken z₀.clean)
    en (fun t => ea (k.sub t)) (fun t => eb (k.sub t))).mpr (j.mpr o)⟩

omit [Fintype I] in
theorem extract (ea : a ∉ s) (eb : b ∉ s) (en : b ≠ a)
    (f : Feasible h B s p r a b t) :
    ∃ E, Tape h B (sites G) (t \ {p,r}) E ∧ Passes B p r a b E := by
  obtain ⟨sub,q,u,w⟩ := f
  obtain ⟨E,e⟩ := Tape.covers z₀.chain
    (sdiff_subset_sdiff sub Subset.rfl) (q.diff z₀.last.whole)
  refine ⟨E,e,(z₀.tape e).2.mp ?_⟩
  rw [sdiff_union_of_subset u]
  have k := z₀.clean.broken sub q (z₀.last.nonempty.mono u)
  exact (start_pair k en (fun t => ea (sub t)) (fun t => eb (sub t))).mp w

end Layout
end
end FastLDMI.Blocking.Route
