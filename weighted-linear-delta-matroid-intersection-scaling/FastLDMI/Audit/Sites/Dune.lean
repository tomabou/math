import FastLDMI.Audit.Sites.Draft
import FastLDMI.Audit.Sites.Many
import FastLDMI.Dune.Seed

/-!
The output list and the final set in the draft have distinct consumers.
`ForestRows` sees all the descriptors. The many-source call receives
the final row list, stored by `Coast.without`. Nothing is copied at
either handoff.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [Fintype V] [DecidableEq K] {l r xs : List V} {q a : V → V}
    {A : Site V K} {p : V} {H D : Finset V} {M : List (Loom.Block V K)}
    {o : Many.Extended.Reply V K}

inductive BeginRows (d : Axis V) (k : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H D : Finset V) (a : V → V) :
    List (Bundle V K) → List V → Many.Extended.Reply V K → ℕ → Prop
  | run {L xs N o i j t} :
      DraftRows d k l r h q B A p H L xs i →
      ForestRows q B k D a L N j →
      SolveRows q B k xs D a B l o t →
      BeginRows d k l r h q B A p H D a N xs o
        (i+j+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.write,.write]+
         t+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
          .read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write,
          .jump,.read,.read,.read,.jump,.write,.write,.write,.write,.write])

theorem begin_iff :
    Dune.Begin d k (Many.Extended.machine d k) (l,r,h,q,B,A,p,H,D,a) (M,s,o) m ↔
      ∃ N xs, BeginRows d k l r h q B A p H D a N xs o m ∧ blocks N = M ∧
        xs.toFinset = s ∧ Ordered d N ∧ Ready d xs := by
  constructor
  · intro z
    cases z with
    | run u t =>
      cases u with
      | run x y =>
        obtain ⟨P,f,rfl,n⟩ := draft_pad x
        obtain ⟨N,g,rfl,b⟩ := forest_pad n y
        exact ⟨_,_,.run f g ((many_iff rfl).mp t),rfl,order_set _ _,b,ready _ _⟩
  rintro ⟨N,xs,y,rfl,rfl,_,_⟩
  cases y with
  | run x q t =>
    obtain ⟨u,n,r⟩ := draft_drop x
    exact .run (.run u (forest_drop n q).1) ((many_iff r).mpr t)

end FastLDMI.Audit.Sites
