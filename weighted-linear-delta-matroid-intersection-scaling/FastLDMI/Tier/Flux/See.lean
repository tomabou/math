import FastLDMI.Tier.Flux.Reach

/-! # An exposed path survives the upward pass -/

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


theorem below (a : Readable policy (z.stage j₀) i) (d : j₀ ≤ k) :
    Readable policy (z.stage 0) i := by
  induction j₀ with
  | zero => exact a
  | succ j ih => exact ih (step_read (z.step ⟨_,d⟩) a) (Nat.le_of_succ_le d)

theorem exposed (a : Readable policy (z.stage k) i) :
    ¬folded ((z.stage 0).nodes ((z.stage 0).m i)) := by
  have b := (below a le_rfl).2
  cases p : (z.stage 0).nodes ((z.stage 0).m i) with
  | point | pair => exact id
  | fork l s B c =>
    rw [p,Path] at b
    exact fun _ => z.bottom _ _ _ _ _ ⟨z.fixed 0 i,p,by
      unfold Traverse.Allowed
      rw [←show (z.stage 0).depth i = (z.stage 0).depth ((z.stage 0).m i) from
        (by obtain ⟨_,_,g⟩ := z.valid 0; exact g.equal _ _ (g.fixed _).symm)]
      exact b.1⟩

theorem step_bound (g : Route.Step policy x w y) (u : y.m i = w.item.hub) :
    policy.threshold ≤ Inventory.size (y.part w.item.hub) →
      policy.within (y.depth i+w.item.len) := by
  cases g with
  | @openAt y h a b l f g =>
    change y.m i = h at u
    rw [g.valid.equal i h (u.trans g.fixed.symm)]
    exact g.allowed

theorem path_up (h : Replay.Run z r e B X T v R) (g : Marked z e T v α u)
    (q : Path policy i (Rewrite.cell (z.stage α) i)
      ((z.stage α).depth i) (u.nodes (u.m i))) :
    Path policy i (Rewrite.cell (z.stage (α.val+1)) i) ((z.stage (α.val+1)).depth i)
      ((splice e F v α u).nodes ((splice e F v α u).m i)) := by
  by_cases a : area z α i
  · rw [fixed_area z α a,Live.inside_labels h α u a,
      show (splice e F v α u).nodes (center e v α) =
        node e F v α u from Function.update_self ..,node,Path]
    exact ⟨step_bound (z.step α) a,by rw [part_eq g a,←deep z α a a]; exact q⟩
  rw [keep_eq z α a,Live.outside_labels h α u a,Live.outside_nodes h g a,←shallow z α a]
  exact q


end
end FastLDMI.Tier.Flux
