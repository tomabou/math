import FastLDMI.Audit.Sites.Edges
import FastLDMI.Arms.Coordinates.Unique

/-!
`PourRows` runs a compact scan, builds its graph and moves existing site
pointers into topological order. The residual list is the second output.
No ambient axis occurs in the execution relation. Equality premises bind
the result of a previous call, as in the original inductive executions.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

variable [DecidableEq K]

inductive PourRows (h : V → V) (B : Matrix V V K) (l : List V) (f : V → K) :
    List (Label V K) → List V → ℕ → Prop
  | run {C j G a P k} : InspectRows h B l f C j →
      G = links B C → a = initial G.result C.live →
      Pushes C.labels G.result C.live a.result P k →
      PourRows h B l f P C.rest
        (j+G.time+a.time+k+
          steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,
            .jump,.read,.write,.write])

theorem pour_pad {P : List (Site V K)} (z : Pour d h B s f P u m) :
    ∃ L, PourRows h B (order d s) f L (order d u) m ∧ project L = P := by
  cases z with
  | @order R j P k e v =>
    obtain ⟨C,b,rfl⟩ := inspect_pad e
    obtain ⟨L,t,rfl⟩ := queue_pad (M := C.labels) v
    have w := (inspect_drop b).2
    refine ⟨L,?_,rfl⟩
    change PourRows _ _ _ _ _ (order d C.rest.toFinset) _
    rw [← w.2]
    exact .run b (links_exact B w).symm rfl t

theorem pour_drop {L : List (Label V K)} {r : List V}
    (z : PourRows h B (order d s) f L r m) :
    Pour d h B s f (project L) r.toFinset m ∧ Named d L ∧ Ready d r := by
  cases z with
  | @run C j G a P k e v w q =>
    obtain ⟨u,x⟩ := inspect_drop e
    obtain ⟨p,b⟩ := queue_drop x.1 q
    rw [links_exact B x] at v
    subst G a
    exact ⟨.order u p,b,x.2⟩

theorem PourRows.exact {l r : List V} {L : List (Label V K)}
    (z : PourRows h B l f L r m) (a : l = order d s) :
    Pour d h B s f (project L) r.toFinset m ∧ Named d L ∧ Ready d r :=
  pour_drop (a ▸ z)

theorem PourRows.unique {L M : List (Label V K)} {l r t : List V}
    (z : PourRows h B l f L r m) (q : PourRows h B l f M t n)
    (v : Ready d l) : L = M ∧ r = t ∧ m = n := by
  obtain ⟨a,b,c⟩ := z.exact v
  obtain ⟨e,g,i⟩ := q.exact v
  obtain ⟨x,y,w⟩ := a.same e
  exact ⟨b.unique g x,c.trans ((congrArg (order d) y).trans i.symm),w⟩

end FastLDMI.Audit.Sites
