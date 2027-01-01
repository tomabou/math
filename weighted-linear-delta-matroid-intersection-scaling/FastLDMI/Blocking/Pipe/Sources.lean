import FastLDMI.Blocking.Pipe.Reply
import FastLDMI.Arms.Dag.Tests

/-! Deterministic decision at the source interval. -/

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


variable [DecidableEq K]

def leaders (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) (i : I) :
    Reply I K :=
  let z := offer (later x y i)
  match o.last S z z with
  | none => .loss ∅
  | some j => .win (.base i j)

def source (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) : Reply I K :=
  match o.last S (offer x) (offer y) with
  | none => .loss ∅
  | some i => if x i = 0 then leaders o S y x i else leaders o S x y i

theorem leaders_ok (o : Arms.Dag.Order I) (u : Tri A)
    (m : Last S (offer x) (offer y) i) (t : x i ≠ 0) :
    Correct A S S x y ∅ (leaders o S x y i) := by
  apply Correct.diff (c₀:=y i / x i)
  change Correct A S S x (later x y i) ∅ _
  have b : later x y i i = 0 := by simp [later,div_mul_cancel₀ _ t]
  have r : Last S (offer x) (offer (later x y i)) i := by
    refine ⟨m.1,.inl t,?_⟩
    intro j n e
    apply m.2.2 _ n
    rcases e with k|k
    · exact Or.inl k
    by_contra! d
    exact k (show later x y i j = 0 from by
      have a : x j = 0 := d.1
      have v : y j = 0 := d.2
      simp [later,a,v])
  unfold leaders
  dsimp only
  split
  · next e =>
    have h := (o.quiet _ _).mp e
    have g : ¬Signal S (later x y i) := by
      rintro ⟨j,n,f⟩;exact f (h j n)
    exact ⟨Subset.rfl,Bound.simple ⟨i,m.1,t⟩ (Along.zero g)⟩
  next j e =>
    have v := (o.high _ _ _).mp e
    exact ground_win m.1 v.1 (fun k => v.2.1 (k ▸ b)) (pair_best u r t b v)

theorem source_ok (o : Arms.Dag.Order I) (u : Tri A)
    (t : Signal S x) : Correct A S S x y ∅ (source o S x y) := by
  unfold source
  split
  · next e =>
    obtain ⟨i,m,f⟩ := t
    exact (f (((o.none _ _ _).mp e) _ m).1).elim
  next i e =>
    have r := (o.some _ _ _ _).mp e
    split
    · next n => exact Correct.swap (leaders_ok o u
        ⟨r.1,r.2.1.symm,fun _ z k => r.2.2 _ z k.symm⟩ (r.2.1.resolve_left (fun v => v n)))
    exact leaders_ok o u r ‹_›

end
end FastLDMI.Blocking.Route.Pipe
