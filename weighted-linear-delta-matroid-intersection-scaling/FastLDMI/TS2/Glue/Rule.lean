import FastLDMI.TS2.Glue.Charges

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {s : Slots U}

/-- A local basis at a split. Equal priorities are legitimate, since
only replacement by an arm of strictly higher level counts as progress. -/
structure Weighted (k : U) (s : Slots U) (B : Matrix U U K) (f : U → K)
    (u : Record U K) : Prop extends u.Correct k s B f where
  all : u.indices = univ.erase k
  paid : ∀ i ∈ u.indices, u.height i ≤ Weight s (u.pick i)

theorem cheap (y : Stamp X Y e k u) (d : Open P C x L X)
    (a : Surface P C x L) (t : Span C e) (p : Frame X x e s)
    {f : U → K} {B : Matrix U U K} (w : Weighted k s B f u) :
    Cheap (Y.read e) := by
  intro i _
  change Y.height (e i) ≤ _
  rw [y.height]
  split
  · exact Nat.zero_le _
  rename_i n
  have m : i ∈ u.indices := by simp [w.all,n]
  refine (w.paid _ m).trans ((account p t d a (w.legal _ m)).trans (card_le_card ?_))
  intro j z
  obtain ⟨b,v,q⟩ := mem_biUnion.mp z
  exact mem_filter.mpr ⟨mem_univ _,(y.pick i j).mpr ⟨n,b,v,(mem_filter.mp q).2⟩⟩

theorem relabel (t : Span C e) (m : Span C g) (a : Cheap (X.read e)) :
    Cheap (X.read g) := by
  obtain ⟨o,b⟩ := t.equiv m
  intro i _
  have u := a (o.symm i) (mem_univ _)
  have c : e (o.symm i) = g i := by rw [← b,o.apply_symm_apply]
  change X.height (e (o.symm i)) ≤ _ at u
  rw [c] at u
  refine u.trans <| card_le_card_of_injOn o (fun j v => ?_) o.injective.injOn
  exact mem_filter.mpr ⟨mem_univ _,by rw [b,← c]; exact (mem_filter.mp v).2⟩

theorem solve (y : Stamp X Y e k u) (d : Open P C x L X)
    (a : Branch P C h q M l φ x L)
    (t : Span C e) (z : e k = h) (f : Frame X x e s)
    (v : Weighted k s (X.contact x e) (X.probe x e k φ) u)
    (p : Alt P.mat) (n : Honest P) (o : Contained C Y) :
    Done P C h q M Y :=
  ⟨o,fun m => relabel t m (cheap y d a.low t f v),
    fun m r b => final y d a t z f v.toCorrect p n m b⟩

end Glue

end
end FastLDMI.TS2
