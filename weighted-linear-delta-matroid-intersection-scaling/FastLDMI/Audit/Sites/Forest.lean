import FastLDMI.Audit.Sites.Plant
import FastLDMI.Arms.TJ.Single

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] {A : Label V K} {D : Finset V}
    {u : V → V} {o : Extended.Reply V K} {L : List (Label V K)}
    {N : List (Bundle V K)} {M : List (Loom.Block V K)}

theorem forest_pad (v : Named d L) (z : Tree.Forest d h B k D u (project L) M m) :
    ∃ N, ForestRows h B k D u L N m ∧ blocks N = M ∧ Ordered d N := by
  induction L generalizing M m with
  | nil =>
    cases z
    exact ⟨_,.nil,rfl,by simp [Ordered]⟩
  | cons A L ih =>
    obtain ⟨p,t⟩ := Named.cons.mp v
    cases z with
    | cons x y =>
      obtain ⟨N,q,rfl,g⟩ := ih t y
      exact ⟨_,.cons ((plant_iff p).mp x) q,rfl,Ordered.cons.mpr ⟨p,g⟩⟩

theorem forest_drop (v : Named d L) (z : ForestRows h B k D u L N m) :
    Tree.Forest d h B k D u (project L) (blocks N) m ∧ Ordered d N := by
  induction L generalizing N m with
  | nil =>
    cases z
    exact ⟨.nil,by simp [Ordered]⟩
  | cons A L ih =>
    obtain ⟨p,t⟩ := Named.cons.mp v
    cases z with
    | cons x y =>
      obtain ⟨q,g⟩ := ih t y
      exact ⟨.cons ((plant_iff p).mpr x) q,Ordered.cons.mpr ⟨p,g⟩⟩

theorem single_iff (v : Ready d A.rows) :
    Extended.machine d k (h,B,A.site,D,u) o m ↔ PlantRows h B k D u A o m :=
  plant_iff v

end FastLDMI.Audit.Sites
