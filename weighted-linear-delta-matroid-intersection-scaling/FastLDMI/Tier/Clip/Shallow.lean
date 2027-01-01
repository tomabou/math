import FastLDMI.Tier.Flux.Window

/-! # Previously visible bits retain their shallower path despite a deeper cut -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


variable {old : Policy}

theorem step_old (h : Route.Step policy x w y) (b : Readable old y i) :
    Readable old x i := by
  cases h with
  | @openAt y j a b₀ l z v =>
    obtain ⟨p,f⟩ := b
    by_cases s : y.m i = j
    · cases v.disk with
      | packet _ pin =>
        rw [pin _ s] at p; contradiction
      | @ordinary s₀ B c u _ =>
        rw [Rewrite.cell,s,u,Path] at f
        refine ⟨?_,?_⟩
        · rw [Traverse.descend,(restored y j _).owner s]
          exact p
        have o (z : Traverse.View V K) (a : y.m (z.below.m i) = j) :
            (Traverse.descend y j l z).nodes (z.below.m i) = z.below.nodes (z.below.m i) := if_pos a
        rw [Rewrite.cell,v.inside s,new_m s,o _ (v.sub s),
          show (Traverse.descend y j l _).depth i = y.depth i+l from if_pos s]
        exact f.2
    refine ⟨?_,?_⟩
    · rw [Traverse.descend,(retained y j _).owner s]
      exact p
    have q : (Traverse.descend y j l z).nodes (y.m i) = y.nodes (y.m i) :=
      if_neg (show y.m (y.m i) ≠ j by rwa [v.valid.fixed])
    rw [Rewrite.cell,v.outside s,old_m s,q,
      show (Traverse.descend y j l z).depth i = y.depth i from if_neg s]
    exact f


theorem shallow_bound (g : Route.Step policy x w y) (u : y.m i = w.item.hub)
    (r₀ : Readable old y i) :
    old.threshold ≤ Inventory.size (y.part w.item.hub) →
      old.within (y.depth i+w.item.len) := by
  cases g with
  | @openAt y j a b₀ l z v =>
    obtain ⟨p,f⟩ := r₀
    change y.m i = j at u
    cases v.disk with
    | packet _ pin => rw [pin _ u] at p; contradiction
    | ordinary tag _ =>
      rw [Rewrite.cell,u,tag,Path] at f
      exact f.1

theorem trace_old (h : Replay.Run z r e B X T v R) (g : Marked z e T v α u)
    (r₀ : Readable old (z.stage (α.val+1)) i)
    (q : Path old i (Rewrite.cell (z.stage α) i)
      ((z.stage α).depth i) (u.nodes (u.m i))) :
    Path old i (Rewrite.cell (z.stage (α.val+1)) i) ((z.stage (α.val+1)).depth i)
      ((splice e F v α u).nodes ((splice e F v α u).m i)) := by
  by_cases a : area z α i
  · rw [fixed_area z α a,Live.inside_labels h α u a,
      show (splice e F v α u).nodes (center e v α) =
        node e F v α u from Function.update_self ..,node,Path]
    exact ⟨shallow_bound (z.step α) a r₀,by rw [part_eq g a,←deep z α a a]; exact q⟩
  rw [keep_eq z α a,Live.outside_labels h α u a,Live.outside_nodes h g a,←shallow z α a]
  exact q


end
end FastLDMI.Tier.Flux
