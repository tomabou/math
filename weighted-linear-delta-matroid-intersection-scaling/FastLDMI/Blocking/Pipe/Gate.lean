import FastLDMI.Blocking.Pipe.Union

/-! Interpreting rank-one certificates as simultaneous cuts
for every possible choice of the two source weights. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}


def Closed (A : I → I → K) (S L : Finset I) (x y : I → K) :=
  ∀ P ⊆ L, ¬Works A S P x y

def Blank (U : Finset I) (x : I → K) := ∀ i ∈ U, x i = 0

omit [Fintype I] [LinearOrder I] in
theorem Signal.ord (h : Signal L x) : Ordinary L (offer x) :=
  Or.inr h

omit [Fintype I] [LinearOrder I] in
theorem Along.ratio (h : Along L x y) : Ratio L (offer x) (offer y) := by
  obtain ⟨c,g⟩ := h
  exact ⟨c,(mul_zero _).symm,(mul_zero _).symm,g⟩

omit [Fintype I] in
theorem Blank.clear (U : Finset I) (x : I → K) : Blank U (erase U x) :=
  fun _ u => if_pos u

omit [Fintype I] in
theorem Dye.clan (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (ρ : I → K) : Clan (tagged S A ρ) L L U (offer p) := by
  refine ⟨a.sub.trans sdiff_subset,?_,?_,(a.lit.mono sdiff_subset).ord,u⟩
  · intro i m
    rw [tagged,if_neg (mem_sdiff.mp (a.sub m)).2]
    exact (h.field _ (a.sub m)).ord
  intro i m
  rw [tagged,if_neg (mem_sdiff.mp (a.sub m)).2]
  exact (a.one i m).ratio

omit [Fintype I] in
theorem Dye.clear (a : Dye A S L U p) : Dye A S L U (erase U p) := by
  refine ⟨a.sub,?_,fun i m => (a.one i m).unmask⟩
  obtain ⟨i,m,x⟩ := a.lit
  exact ⟨i,m,by rwa [erase,if_neg (mem_sdiff.mp m).2]⟩

theorem Bound.closed (h : Guide A S L) (a : Bound A S L U x y) :
    Closed A S L x y := by
  obtain ⟨p,g,q,z⟩ := a
  intro P l w
  obtain ⟨ρ,b⟩ := w.choice
  exact (g.clear.clan h (Blank.clear _ _) ρ).impossible (h.upper.tagged S ρ)
    q.unmask.ratio z.unmask.ratio l b

theorem Dye.reduce (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (m : P ⊆ L) (w : Works A S P x y) :
    Works A S (P \ U) p y ∧
      ∃ ρ, Track (tagged S A ρ) U (offer x) (P ∩ U) := by
  obtain ⟨ρ,b⟩ := w.choice
  obtain ⟨d,z⟩ := (a.clan h u ρ).reduce (h.upper.tagged S ρ) r.ratio m b
  exact ⟨Selected.works h.upper d,ρ,z⟩

theorem Dye.avoid (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (m : P ⊆ L) (w : Works A S P p y) :
    Disjoint P U := by
  obtain ⟨ρ,b⟩ := w.choice
  exact (a.clan h u ρ).avoid (h.upper.tagged S ρ) m b

theorem Dye.impossible (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (c : Closed A S L p y) :
    Closed A S L x y :=
  fun _ m w => c _ (sdiff_subset.trans m) (a.reduce h u r m w).1

end
end FastLDMI.Blocking.Route.Pipe
