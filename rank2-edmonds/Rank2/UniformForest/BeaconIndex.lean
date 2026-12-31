import Rank2.UniformForest.BeaconTrace
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Forest.GroupWrite Forest.Retry Forest.Secant UniformDense
open scoped Classical

namespace Beacon
variable {H : Type} [Fintype H] {D : Deck m H} {D₀ : Deck m Y.nodes}
    {x : A K} {h : K → ℕ}


abbrev Index (m : ℕ) := Vector (Option (Signal m)) m

def push (a : Fin m × Signal m) (x : Index m) :=
  x.set a.1.val (some a.2) a.1.isLt

def load : List (Fin m × Signal m) → Run (Index m)
  | [] => clear m none
  | i::l => UniformDense.pass (load l) fun x => .step (push i x) 26

noncomputable def sign (D : Deck m Y.nodes) (k : D.Keys) :=
  (atRoot Y (D.owner k),(D.extra.get k).2)

noncomputable def Coherent (D : Deck m Y.nodes) (v : Y.nodes → Option D.Keys)
    (x : Index m) :=
  ∀ i, x.get (atRoot Y i) = (v i).map fun k => (D.extra.get k).2

theorem inserted {D : Deck m Y.nodes} {v : Y.nodes → Option D.Keys}
    {x : Index m} (h : Coherent D v x) (k : D.Keys) :
    Coherent D (scatter D.owner (fun _ => True) k v) (push (sign D k) x) := by
  intro i
  unfold push
  rw [get_write]
  unfold sign scatter
  by_cases e : D.owner k = i
  · subst i
    simp
  · have ht : atRoot Y (D.owner k) ≠ atRoot Y i := fun h => e (distinct_roots Y h)
    simp [ht,Function.update_of_ne (Ne.symm e),h i]

theorem supplied (D : Deck m Y.nodes) (l : List D.Keys) :
    Post (load (l.map (sign D))) (6*m+6+l.length*30) 0
      (Coherent D (winners D.owner (fun _ => True) l)) := by
  induction l with
  | nil => exact ⟨fun j => get_clear none _,le_rfl,le_rfl⟩
  | cons i l ih =>
    exact (ih.pass (w':=26) (b':=0) (f:=fun t => .step (push (sign D i) t) 26)
      (fun _ ht => ⟨inserted ht i,le_rfl,le_rfl⟩)).mono
        (by simp only [List.length_cons,Nat.succ_mul];omega) le_rfl

theorem found (v : Travel.Deck Y D₀) :
    Post (load v.extra) (6*m+6+D₀.extra.length*30) 0 (Coherent D₀ D₀.index) := by
  have he : v.extra = (List.finRange D₀.extra.length).map (sign D₀) := by
    rw [v.valid]
    change _ = (List.finRange D₀.extra.length).map
      ((fun x => (atRoot Y x.1,x.2)) ∘ D₀.extra.get)
    rw [← List.map_map,List.finRange,List.map_ofFn]
    exact congrArg (List.map _) (List.ofFn_get D₀.extra).symm
  rw [he]
  have hh := supplied D₀ (List.finRange D₀.extra.length)
  rw [List.length_finRange] at hh
  exact hh

end Beacon
end Rank2.UniformForest.Interior
