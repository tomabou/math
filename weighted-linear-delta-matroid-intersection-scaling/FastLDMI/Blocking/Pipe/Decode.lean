import FastLDMI.Blocking.Pipe.Lift

/-! Decoding proceeds backwards. A later reservation erases an
earlier reservation of the same color before any column is fetched. -/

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

variable {cl : I → Finset I} {plan : Plan I K}

omit [Fintype I]

theorem Path.unique (o : Tri A) (u : Path A S U x T) (v : Path A S U x R) : T = R :=
  beat_equal ((u 0).best (o.tagged S 0) ((v 0).track (o.tagged S 0)))
    ((v 0).best (o.tagged S 0) ((u 0).track (o.tagged S 0)))

theorem Expansion.unique (o : Tri A) (f : Expansion A S cl plan P)
    (g : Expansion A S cl plan Q) : P = Q := by
  induction f generalizing Q with
  | base => cases g;rfl
  | add a _ ih =>
    cases g with
    | add b _ => rw [ih b]
  | put a p ih =>
    cases g with
    | put b q => rw [ih b,p.unique o q]

def Sealed (cl : I → Finset I) (R : Finset I) :=
  ∀ i ∈ R, cl i ⊆ R

theorem Partition.split (d : Partition A S L cl) (u : U ⊆ L \ S) (g : Grouped cl U)
    (s : Sealed cl R) :
    whole cl U ⊆ R ∨ Disjoint (whole cl U) R := by
  by_cases n : Disjoint (whole cl U) R
  · exact .inr n
  obtain ⟨i,t,v⟩ := not_disjoint_iff.mp n
  obtain ⟨j,l,m⟩ := mem_biUnion.mp t
  rw [g.classOf l,←d.same _ (u l) _ m]
  exact .inl (s i v)

theorem Partition.seal (d : Partition A S L cl) (u : U ⊆ L \ S)
    (s : Sealed cl R) :
    Sealed cl (R ∪ whole cl U) := by
  intro j e
  rcases mem_union.mp e with v|v
  · exact (s _ v).trans subset_union_left
  obtain ⟨i,t,w⟩ := mem_biUnion.mp v
  rw [d.same _ (u t) _ w]
  exact fun k m => mem_union_right _ (mem_biUnion.mpr ⟨i,t,m⟩)

inductive Decode (A : I → I → K) (S : Finset I) (cl : I → Finset I) :
    Plan I K → Finset I → Finset I → ℕ → Prop
  | base {i j R} : Decode A S cl (.base i j) R ({i,j} \ R) 0
  | add {i a R Q n} : Decode A S cl a R Q n →
      Decode A S cl (.add i a) R (Q ∪ ({i} \ R)) n
  | skip {U H x a R Q n} : whole cl U ⊆ R → Decode A S cl a R Q n →
      Decode A S cl (.put U H x a) R Q n
  | fetch {U H x a R Q T n} : ¬whole cl U ⊆ R →
      Path A S (whole cl U ∩ H) x T →
      Decode A S cl a (R ∪ whole cl U) Q n →
      Decode A S cl (.put U H x a) R (Q ∪ T) (n + T.card)

theorem Decode.unique (o : Tri A) {m n : ℕ} (f : Decode A S cl plan R P n)
    (g : Decode A S cl plan R Q m) : P = Q ∧ n = m := by
  induction f generalizing Q m with
  | base => cases g;exact ⟨rfl,rfl⟩
  | add _ ih =>
    cases g with
    | add h => simp [ih h]
  | skip a _ ih =>
    cases g with
    | skip _ h => exact ih h
    | fetch b => exact (b a).elim
  | fetch a p _ ih =>
    cases g with
    | skip b => exact (a b).elim
    | fetch _ q h => simp [p.unique o q,ih h]

end
end FastLDMI.Blocking.Route.Pipe
