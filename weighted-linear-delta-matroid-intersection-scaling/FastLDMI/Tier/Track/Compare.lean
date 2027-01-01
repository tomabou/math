import FastLDMI.Tier.Track.Weave

/-! # The actual plane at an opened small branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}

theorem pull_local (y : DTree.Warp (F α) ρ o b) (z : Route.Locus policy F)
    (e : V ≃ Fin m₀) :
    Tier.Local (DTree.down (F α) ρ) (DTree.pulled z e α.isLt.le ρ) := by
  intro i j n
  exact y.grouped z _ _ (DTree.pulled_local z e α.isLt.le ρ n)

theorem assemble (y : DTree.Warp (F α) ρ o b) {p : V → ℤ}
    (r : Rewrite.Origin e (z.stage α.val) (z.stage (α.val+1)) (F α) E N G A f p)
    (k : ∀ i, let l := DTree.below ρ (DTree.down (F α) ρ) i
      Same (DTree.pulled z e α.isLt.le l * graph (pull l D) 0)
        (block l A * graph (pull l D) 0)) :
    Same (DTree.pulled z e α.isLt ρ * graph (pull ρ D) 0)
      (block ρ N * graph (pull ρ D) 0) := by
  have s := y.outer (z.step α)
  obtain ⟨c,d⟩ := r.sheet.heads s
  have t : Same (DTree.pulled z e α.isLt.le ρ * graph (pull ρ D) 0)
      (block ρ A * graph (pull ρ D) 0) := by
    apply weave_same (pull_local y z e) (r.sheet.localMap s)
    · intro i
      rw [block_block]
      exact (r.sheet.children s d i).toSafe.plane _
    intro i
    rw [block_block,child_cut,DTree.pulled,block_block]
    exact k _
  rw [r.coord s,DTree.pulled,Route.Locus.entry,Sectional.block_mul (y.arg e)
    (Sectional.confined_split (Route.confined_motion (z.step α).good
      (Trial.localize e (z.step α).good))),Matrix.mul_assoc,Matrix.mul_assoc]
  exact t.map _

theorem agreement (d : t ≤ a) (g : Rewrite.Choice (z.stage 0) D θ)
    (u : z.contact = Route.roots (z.stage 0))
    (s : DTree.Slice (z.stage t) ρ o) (b : Fintype.card W < policy.threshold)
    (y : Stored E (z.stage t).bank ((z.stage t).part (ρ o)) (ρ o)
      (z.stage t).q N ((z.stage t).nodes (ρ o))) (e : V ≃ Fin m₀) :
    Same (DTree.pulled z e d ρ * graph (pull ρ D) 0)
      (block ρ N * graph (pull ρ D) 0) := by
  induction t generalizing W E N with
  | zero => exact leaf g u s b y e
  | succ t ih =>
    let α : Fin a := ⟨t,d⟩
    have m := z.step α
    have n : (z.stage (t+1)).m (ρ o) = ρ o := s.span.mem o
    by_cases c : ρ o = (F α).item.hub
    · obtain ⟨w,p⟩ := s.exposed m c
      rw [c] at y
      obtain ⟨Q,B,f,r,h⟩ := Rewrite.Origin.load e m y
      apply assemble p h
      obtain ⟨a₀,c₀⟩ := h.sheet.heads (p.outer m)
      intro i
      exact ih α.isLt.le (p.child m c₀ i)
        (lt_of_le_of_lt (Fintype.card_le_of_injective _ Subtype.val_injective) b)
        (child_store p h c₀ i)
    rw [DTree.pulled_skip s e c]
    have r := Rewrite.retain_old (i:=ρ o) m (fun r => c (n.symm.trans r)) (P:=E) (M:=N)
      (by rw [Rewrite.cell,n]; exact y)
    have h : (z.stage t).m (ρ o) = ρ o := (s.skip m c).span.mem o
    change Stored E _ ((z.stage t).part ((z.stage t).m (ρ o))) _ _ N _ at r
    rw [h] at r
    exact ih α.isLt.le (s.skip m c) b r


end
end FastLDMI.Tier.Track
