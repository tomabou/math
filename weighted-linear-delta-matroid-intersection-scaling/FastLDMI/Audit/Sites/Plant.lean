import FastLDMI.Audit.Sites.Weave
import FastLDMI.Audit.Sites.Split
import FastLDMI.Arms.TJ.Tree.Plant

/-!
During the recursive TJ construction each forest entry keeps the row
pointer of the very site on which its response circuit was built.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] {A : Label V K} {D : Finset V}
    {u : V → V} {o : Extended.Reply V K} {L : List (Label V K)}

mutual
inductive PlantRows (h : V → V) (B : Matrix V V K) (k : ℕ)
    (D : Finset V) (u : V → V) : Label V K → Extended.Reply V K → ℕ → Prop
  | base {A} : A.rows.length ≤ 2 →
      PlantRows h B k D u A (baseRows A.rows A.site D u).result
        (TF.inspect+(baseRows A.rows A.site D u).time)
  | branch {A P N o x y z} : 2 < A.rows.length →
      SplitRows h B k A.rows D P x →
      ForestRows h B k D u P N y →
      WeaveRows B A D u N o z →
      PlantRows h B k D u A o (TF.inspect+x+y+z)

inductive ForestRows (h : V → V) (B : Matrix V V K) (k : ℕ)
    (D : Finset V) (u : V → V) :
    List (Label V K) → List (Bundle V K) → ℕ → Prop
  | nil : ForestRows h B k D u [] [] (steps [.read,.jump,.write])
  | cons {A o P N x y} :
      PlantRows h B k D u A o x →
      ForestRows h B k D u P N y →
      ForestRows h B k D u (A::P) (⟨A.rows,o⟩::N)
        (steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,.write,.write]+x+y)
end

theorem plant_pad {X : Site V K} (z : Tree.Plant d h B k D u X o m) :
    ∀ A : Label V K, A.site = X → Ready d A.rows → PlantRows h B k D u A o m := by
  refine Tree.Plant.rec
    (motive_1 := fun X o m _ => ∀ A : Label V K, A.site = X →
      Ready d A.rows → PlantRows h B k D u A o m)
    (motive_2 := fun P M m _ => ∀ L, project L = P → Named d L →
      ∃ N, ForestRows h B k D u L N m ∧ blocks N = M ∧ Ordered d N)
    ?_ ?_ ?_ ?_ z
  · rintro _ b A rfl p
    rw [← base_exact (A:=A.site) p]
    exact .base (p.len.symm ▸ b)
  · rintro _ P M o x y z b w _ g ih A rfl p
    obtain ⟨L,v,rfl,j⟩ := split_pad p w
    obtain ⟨N,q,rfl,t⟩ := ih L rfl j
    exact .branch (p.len.symm ▸ b) v q ((weave_iff p t).mp g)
  · intro L e _
    obtain rfl : L = [] := by simpa [project] using e
    exact ⟨_,.nil,rfl,by simp [Ordered]⟩
  intro X o P M x y _ _ i j L e p
  cases L with
  | nil => simp [project] at e
  | cons A L =>
    simp only [project,List.map_cons,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨w,b⟩ := Named.cons.mp p
    obtain ⟨N,q,rfl,t⟩ := j L rfl b
    exact ⟨_,.cons (i A rfl w) q,rfl,Ordered.cons.mpr ⟨w,t⟩⟩

theorem plant_drop (z : PlantRows h B k D u A o m) :
    Ready d A.rows → Tree.Plant d h B k D u A.site o m := by
  refine PlantRows.rec
    (motive_1 := fun A o m _ => Ready d A.rows → Tree.Plant d h B k D u A.site o m)
    (motive_2 := fun P N m _ => Named d P →
      Tree.Forest d h B k D u (project P) (blocks N) m ∧ Ordered d N)
    ?_ ?_ ?_ ?_ z
  · intro A b p
    rw [base_exact (A:=A.site) p]
    exact .base (p.len ▸ b)
  · intro A L N o x y z b w _ g ih p
    obtain ⟨v,j⟩ := w.exact p
    obtain ⟨q,t⟩ := ih j
    exact .branch (p.len ▸ b) v q ((weave_iff p t).mpr g)
  · intro _
    exact ⟨.nil,by simp [Ordered]⟩
  intro A o L N x y _ _ i j p
  obtain ⟨w,b⟩ := Named.cons.mp p
  obtain ⟨q,t⟩ := j b
  exact ⟨.cons (i w) q,Ordered.cons.mpr ⟨w,t⟩⟩

theorem plant_iff (p : Ready d A.rows) :
    Tree.Plant d h B k D u A.site o m ↔ PlantRows h B k D u A o m :=
  ⟨fun z => plant_pad z A rfl p, fun z => plant_drop z p⟩

end FastLDMI.Audit.Sites
