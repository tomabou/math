import FastLDMI.Audit.Sites.KeyDraft
import FastLDMI.Audit.Sites.KeyMany
import FastLDMI.Audit.Sites.Dune

/-!
Compose the three physical preparations for a mixed site. The only
mask inputs from outside are the site's mask, star mask and dummy
bits already held by the caller. `BeginKeys` retains the independently
queried final mask as well as the ordered rows.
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
    {o : Many.Extended.Reply V K} {N : List (Bundle V K)} {W : List (Channel V K)}
    {z : Audit.Sparse.Buffer V} {cells : V → Bool}

inductive BeginKeys (z : Audit.Sparse.Buffer V) (d : Axis V) (k : ℕ) (l r : List V)
    (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V) (H D : Finset V) (a : V → V) :
    List (Channel V K) → (V → Bool) → List V → Many.Extended.Reply V K → ℕ → Prop
  | run {L cells xs N o i j t} :
      DraftKeys z d k l r h q B A p H L cells xs i →
      ForestKeys z q B k D (bits D) a L N j →
      SolveKeys z q B k xs (.dense cells) D (bits D) a B l o t →
      BeginKeys z d k l r h q B A p H D a N cells xs o
        (i+j+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.write,.write]+
         t+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
          .read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write,
          .jump,.read,.read,.read,.jump,.write,.write,.write,.write,.write])

theorem begin_keys (z : Audit.Sparse.Buffer V)
    (u : BeginRows d k l r h q B A p H D a N xs o m) :
    ∃ W cells, BeginKeys z d k l r h q B A p H D a W cells xs o m ∧ bundles W = N := by
  cases u with
  | run y v t =>
    obtain ⟨L,b,s,rfl⟩ := draft_keys z y
    obtain ⟨_,g,e⟩ := s.exact
    obtain ⟨W,w,rfl,_⟩ := forest_keys z (bit_spec D) g v
    exact ⟨_,_,.run s w ((solve_keys z e (bit_spec D)).mp t),rfl⟩

theorem BeginKeys.exact (u : BeginKeys z d k l r h q B A p H D a W cells xs o m) :
    BeginRows d k l r h q B A p H D a (bundles W) xs o m ∧
      Channels W ∧ Mask.Shows (.dense cells) xs.toFinset := by
  cases u with
  | run y v t =>
    obtain ⟨s,g,e⟩ := y.exact
    obtain ⟨w,h⟩ := forest_forget (bit_spec D) g v
    exact ⟨.run s w ((solve_keys z e (bit_spec D)).mpr t),h,e⟩

theorem dune_iff (z : Audit.Sparse.Buffer V) :
    Dune.Begin d k (Many.Extended.machine d k) (l,r,h,q,B,A,p,H,D,a) (M,s,o) m ↔
      ∃ W cells xs, BeginKeys z d k l r h q B A p H D a W cells xs o m ∧
        blocks (bundles W) = M ∧ xs.toFinset = s ∧ Ordered d (bundles W) ∧ Ready d xs ∧
        Channels W ∧ Mask.Shows (.dense cells) xs.toFinset := by
  rw [begin_iff]
  constructor
  · rintro ⟨N,xs,t,v,e,y,i⟩
    obtain ⟨W,c,g,rfl⟩ := begin_keys z t
    exact ⟨_,_,_,g,v,e,y,i,g.exact.2⟩
  rintro ⟨W,c,xs,g,v,e,y,i,_⟩
  exact ⟨_,_,g.exact.1,v,e,y,i⟩

end FastLDMI.Audit.Sites
