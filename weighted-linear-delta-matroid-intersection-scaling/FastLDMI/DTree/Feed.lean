import FastLDMI.DTree.Stamp

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Propagating certificates through a single local answer -/

variable {d : t ≤ k} {G : W → I} {α : Fin k} {b : Answer W K}
    {D : Finset W} {hold : Prop} {r : W → K} {a₀ : Heads G}

def requires (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k)
    (ρ : W → V) (a₀ : Heads G) (hold : Prop) : Online.Post G K :=
  fun i => Claim z σ d (below ρ G i) (a₀ i) hold

def react (s : Traverse.Entry V K) (ρ : W → V) (o h : W) (b : Answer W K) : Answer W K :=
  ⟨b.chosen,wire s ρ o h *ᵥ b.ray⟩

omit [Fintype V] [Fintype W] in
theorem wire_eq (ρ : W → V) (o h : W) (q : s.frame = none) : wire s ρ o h = 1 := by
  rw [wire,arrow,q]
  exact lead_one _

theorem accepted (w : Warp (J α) ρ o h) (z : Route.Locus policy J) (σ : V ≃ Fin m)
    {a : Heads (down (J α) ρ)} {c : Replies (down (J α) ρ) K}
    (p : let v := r ᵥ* wire (J α) ρ o h
         Online.Witness a (bar (v o)) (look o (pulledRow (J α) ρ o) v) (crossed (J α) ρ) o
           (requires z σ α.isLt.le ρ a (r h ≠ 0 ∧ (J α).frame = none)) c b) :
    Claim z σ α.isLt ρ h (r h ≠ 0) (react (J α) ρ o h b) ∧
      r ⬝ᵥ (react (J α) ρ o h b).ray ≠ 0 := by
  obtain ⟨Q,u,l⟩ := Raised.join (a₀:=a) (c:=c) (w.grouped z)
    (fun i => (p.given i).raised)
  have s := z.step α
  have k : Meets (fuse o (pulledRow (J α) ρ o) (crossed (J α) ρ) * Bundle.direct _ Q)
      o (r ᵥ* wire (J α) ρ o h) b.ray := by
    rw [p.ray]
    exact l.report (w.ready s).exact.unit (tight_alt (w.alt s) _) p.unit
  have e : Faced z σ α.isLt.le ρ b.chosen (Bundle.direct _ Q) := p.chosen.symm ▸ u
  obtain ⟨y,j⟩ := w.climb z e k
  have keep : r h ≠ 0 → ∀ i, (z.stage (α.val+1)).bank.owner (ρ i) = none → i ∉ b.chosen := by
    intro l i n
    obtain ⟨j,u⟩ := owner_free s (w.span.mem i) n
    let g := down (J α) ρ
    have e := (p.given (g i)).fixed ⟨l,j⟩ ⟨i,rfl⟩ u
    change i ∉ b.chosen
    rw [p.chosen]
    exact fun t => e (by rw [← cut_paste g (fun i => (c i).chosen) (g i)]; exact (mem_cut g).mpr t)
  refine ⟨⟨y,?_,keep,?_⟩,j⟩
  · change Stamp _ ρ b.chosen
    rw [p.chosen]
    refine Stamp.join (G:=down (J α) ρ)
      (fun i k n => w.grouped z i k (coarsens z α.isLt.le _ _ n)) (fun i => ?_)
    rw [choices,cut_paste]
    exact (p.given i).stamp
  refine Informs.up (b:=react (J α) ρ o h b) (r:=r) w y j keep ?_
  change Informs _ _ _ (b.chosen.image ρ)
  rw [p.chosen]
  refine Informs.join α.isLt.le (w.grouped z) (fun i => ?_)
  rw [choices,cut_paste]
  exact (p.given i).informs

end
end FastLDMI.DTree
