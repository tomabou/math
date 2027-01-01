import FastLDMI.Audit.Sites.StampedSplit
import FastLDMI.Audit.Sites.KeyWeave
import FastLDMI.Audit.Sites.Forest

/-!
The bivariate recursion carries the descriptor and its indexing
method. `D` denotes the supplied bit table. Branches of the recursion
obtain their daughter tables from `SplitKeys`. The child result keeps
the same dictionary for later tests in the parent.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] {A : Label V K} {D : Finset V} {bit : V → Bool}
    {u : V → V} {o : Extended.Reply V K} {L : List (Label V K)}
    {P : List (Card V K)} {N : List (Bundle V K)} {M : Mask V} {z : Audit.Sparse.Buffer V}

mutual
inductive PlantKeys (z : Audit.Sparse.Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (D : Finset V) (bit : V → Bool) (u : V → V) :
    Label V K → Mask V → Extended.Reply V K → ℕ → Prop
  | base {A M} : A.rows.length ≤ 2 →
      PlantKeys z h B k D bit u A M (baseKeys M bit u A).result
        (TF.inspect+(baseKeys M bit u A).time)
  | branch {A M P N o x y t} : 2 < A.rows.length →
      SplitKeys z h B k A.rows D P x →
      ForestKeys z h B k D bit u P N y →
      WeaveKeys M bit B A u N o t →
      PlantKeys z h B k D bit u A M o (TF.inspect+x+y+t)

inductive ForestKeys (z : Audit.Sparse.Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (D : Finset V) (bit : V → Bool) (u : V → V) :
    List (Card V K) → List (Channel V K) → ℕ → Prop
  | nil : ForestKeys z h B k D bit u [] [] (steps [.read,.jump,.write])
  | cons {A o P N x y} :
      PlantKeys z h B k D bit u A.label (.keyed A.keys) o x →
      ForestKeys z h B k D bit u P N y →
      ForestKeys z h B k D bit u (A::P) (⟨A.keys,o⟩::N)
        (steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,.write,.write]+x+y)
end

theorem plant_keys (z : Audit.Sparse.Buffer V) (b : ∀ i, bit i = true ↔ i ∈ D)
    (q : PlantRows h B k D u A o m) :
    ∀ M, M.Shows A.site.zone → PlantKeys z h B k D bit u A M o m := by
  refine PlantRows.rec
    (motive_1 := fun A o m _ => ∀ M, M.Shows A.site.zone → PlantKeys z h B k D bit u A M o m)
    (motive_2 := fun L N m _ => ∀ P, labels P = L → Cards P →
      ∃ W, ForestKeys z h B k D bit u P W m ∧ bundles W = N ∧ Channels W)
    ?_ ?_ ?_ ?_ q
  · intro A v M a
    rw [← baseKeys_exact a b]
    exact .base v
  · intro A L N o x y t e w _ g ih M a
    obtain ⟨P,p,rfl⟩ := split_keys z w
    obtain ⟨W,i,rfl,v⟩ := ih P rfl p.exact.2
    exact .branch e p i ((weaveKeys_iff a b v).mpr g)
  · intro P e _
    obtain rfl : P = [] := by simpa [labels] using e
    exact ⟨_,.nil,rfl,by simp [Channels]⟩
  intro A o L N x y _ _ i j P e t
  cases P with
  | nil => simp [labels] at e
  | cons X P =>
    simp only [labels,List.map_cons,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp t
    obtain ⟨W,r,rfl,y⟩ := j P rfl w
    exact ⟨_,.cons (i _ v.shows) r,rfl,List.forall_mem_cons.mpr ⟨v,y⟩⟩

theorem plant_forget (b : ∀ i, bit i = true ↔ i ∈ D)
    (q : PlantKeys z h B k D bit u A M o m) :
    M.Shows A.site.zone → PlantRows h B k D u A o m := by
  refine PlantKeys.rec
    (motive_1 := fun A M o m _ => M.Shows A.site.zone → PlantRows h B k D u A o m)
    (motive_2 := fun P W m _ => Cards P →
      ForestRows h B k D u (labels P) (bundles W) m ∧ Channels W)
    ?_ ?_ ?_ ?_ q
  · intro A M v a
    rw [baseKeys_exact a b]
    exact .base v
  · intro A M P W o x y t e w _ g ih a
    obtain ⟨p,v⟩ := w.exact
    obtain ⟨i,y⟩ := ih v
    exact .branch e p i ((weaveKeys_iff a b y).mp g)
  · intro _
    exact ⟨.nil,by simp [Channels]⟩
  intro X o P W x y _ _ i j p
  obtain ⟨v,w⟩ := List.forall_mem_cons.mp p
  obtain ⟨r,y⟩ := j w
  exact ⟨.cons (i v.shows) r,List.forall_mem_cons.mpr ⟨v,y⟩⟩

theorem single_keys (z : Audit.Sparse.Buffer V) (v : Ready d A.rows)
    (a : M.Shows A.site.zone) (b : ∀ i, bit i = true ↔ i ∈ D) :
    Extended.machine d k (h,B,A.site,D,u) o m ↔ PlantKeys z h B k D bit u A M o m :=
  (single_iff v).trans ⟨fun q => plant_keys z b q M a, fun q => plant_forget b q a⟩

end FastLDMI.Audit.Sites
