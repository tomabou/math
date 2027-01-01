import FastLDMI.HI.Traverse

/-!
# The two sides of a contraction

The base route reaches the first exit through the common ancestor,
or through the newly inserted auxiliary pair. Every old activity in
the branch extends that route. Exposing a new entrance folds its tail
onto the opposite route, independently of any common prefix.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B : Board T I R K} {G : Frame T I R K} {d : ℕ}
    {a b c e g x y u v : V T I R} {P Q H Y Z : Finset (V T I R)}
    {k : Finset R} {τ : V T I R → V T I R}

structure Wing (B : Board T I R K) (d : ℕ) (G : Frame T I R K)
    (k : Finset R) (τ : V T I R → V T I R)
    (a e c u : V T I R) (Z P : Finset (V T I R)) : Prop where
  branch : Branch B c u P
  pass : Pass B P G d k τ
  start : Trace G d k a e (τ c) Z
  away : Disjoint Z (B.span P)
  same : τ u = u

structure Reveal (G : Frame T I R K) (a b x u v : V T I R)
    (S : Finset (V T I R)) : Prop where
  before : G.rank a < G.rank b
  young : G.rank b < G.rank x
  contact : G.rank v < G.rank x
  timely : Timely G.matrix G.rank b x S
  mark : G.mask x = G.mask u ∆ G.mask v ∆ G.mask b
  count : G.level x + G.level b = G.level u + G.level v

namespace Wing
variable (l : Wing B d G k τ a e c u Z P) (forest : Forest B d)
include l forest

theorem retain (hi : x ∈ B.span P) (act : x ∈ B.active) :
    ∃ S ⊆ Z ∪ B.span P, Trace G d k a e x S :=
  (l.branch.continue_path forest l.pass l.start l.away).2 _ hi act

theorem end_trace : ∃ S ⊆ Z ∪ B.span P, Trace G d k a e u S := by
  simpa only [l.same] using
    (l.branch.continue_path forest l.pass l.start l.away).1

theorem expose (r : Wing B d G k τ a e g v Y Q)
    (alt : Alt G.matrix) (inj : Function.Injective G.rank)
    (split : Disjoint (B.span P) (Y ∪ B.span Q))
    (first : FirstEdge G.matrix G.rank (B.span P) (Y ∪ B.span Q) u v)
    (here : x ∈ P)
    (showing : Reveal G a (τ (B.parent x)) x u v H)
    (left : B.span P ⊆ H) (right : Y ∪ B.span Q ⊆ H) :
    ∃ S ⊆ H, Trace G d k a e x S := by
  obtain ⟨U,subU,s⟩ := l.branch.route forest l.pass here
  obtain ⟨W,subW,t⟩ := r.end_trace forest
  have sub : U ∪ W ⊆ H := union_subset (subU.trans left) (subW.trans right)
  exact ⟨W ∪ U,union_subset (subW.trans right) (subU.trans left),
    s.expose t alt inj (first.mono subU subW) (split.mono subU subW)
      showing.before showing.contact showing.young (showing.timely.mono sub)
      showing.mark showing.count⟩

end Wing
end FastLDMI.HI
