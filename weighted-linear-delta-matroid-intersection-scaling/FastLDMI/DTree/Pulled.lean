import FastLDMI.DTree.Rotor
import FastLDMI.DTree.Stem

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

/-! # Reading ordered product entries on a component -/

theorem entry_local (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) :
    Tier.Local (z.group σ t) (z.entry σ t d) := by
  induction t with
  | zero => exact Tier.Local.slide (z.stored_grouped σ d)
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    rw [Route.Locus.entry]
    apply LocalTo.mul
    · intro i j n
      by_cases m : i = j
      · rw [m]
      have p := Route.confined_motion (z.step α).good (Trial.localize σ (z.step α).good)
        i j (fun a => n (a.trans (one_apply_ne m)))
      have index (l : H (Fin _)) : Sectional.lift (Trial.region σ (J α)) l →
          Trial.region σ (J α) (Tier.slot l) := by cases l <;> exact id
      exact z.together (index _ p.1) (index _ p.2)
    intro i j n
    exact z.coarser (ih (Nat.le_of_succ_le d) n) (Nat.le_succ t) d

def pulled (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V) :=
  Tier.block (σ ∘ ρ) (z.entry σ t d)

omit [Fintype W] [DecidableEq W] in
theorem pulled_local (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V) :
    Tier.Local ((z.stage t).m ∘ ρ) (pulled z σ d ρ) := by
  have a := Tier.Local.restrict (entry_local z σ d) (σ ∘ ρ)
  have e : z.group σ t ∘ (σ ∘ ρ) = (z.stage t).m ∘ ρ := by
    ext; simp [Route.Track.group]
  rw [e] at a
  exact a

omit [Fintype W] [DecidableEq W] [Fintype I] in
theorem pulled_weave (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k)
    {G : W → I} (a : ∀ i j, (z.stage t).m (ρ i) = (z.stage t).m (ρ j) → G i = G j) :
    weave G (fun i => pulled z σ d (below ρ G i)) = pulled z σ d ρ := by
  have b := Tier.Local.weave (M:=pulled z σ d ρ) (g:=G)
    (fun {_ _} n => a _ _ (pulled_local z σ d ρ n))
  simp only [pulled,Tier.block_block] at b
  exact b

omit [Fintype W] in
theorem pulled_zero (z : Route.Locus policy J) (σ : V ≃ Fin m) (ρ : W → V)
    (p : Function.Injective ρ) :
    pulled z σ (Nat.zero_le k) ρ = slide (z.contact.submatrix ρ ρ) := by
  classical
  have span : Span (Set.range (σ ∘ ρ)) (σ ∘ ρ) :=
    ⟨σ.injective.comp p,fun i => ⟨i,rfl⟩,fun _ u => u⟩
  rw [pulled,Route.Locus.entry,Tier.block_slide span]
  congr 1
  ext; simp [Route.Locus.stored,Stream.root]

variable {α : Fin k}

omit [Fintype W] [DecidableEq W] in
theorem pulled_skip (p : Slice (z.stage (α.val+1)) ρ h) (σ : V ≃ Fin m)
    (n : ρ h ≠ (J α).item.hub) :
    pulled z σ α.isLt ρ = pulled z σ α.isLt.le ρ := by
  have v := Route.confined_motion (z.step α).good (Trial.localize σ (z.step α).good)
  have a (i : W) : ¬Trial.region σ (J α) ((σ ∘ ρ) i) := by
    simpa [Trial.region] using p.away (z.step α) n i
  have b (i : H W) : ¬Sectional.lift (Trial.region σ (J α)) (Tier.both (σ ∘ ρ) i) := by
    cases i <;> exact a _
  rw [pulled,pulled,Route.Locus.entry]
  ext i j
  rw [Tier.block,submatrix_apply,Matrix.mul_apply]
  have e (l : H (Fin m)) :
      motion σ (J α) (Tier.both (σ ∘ ρ) i) l = (1 : Polar.Change (Fin m) K) (Tier.both (σ ∘ ρ) i) l := by
    by_contra r; exact b _ (v _ _ r).1
  simp only [e,one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rfl

theorem pulled_warp (w : Warp (J α) ρ o h) (σ : V ≃ Fin m) :
    pulled z σ α.isLt ρ = ((arrow (J α) ρ o h).change *
      fuse o ((J α).item.row ∘ ρ) ((J α).item.low.B.submatrix ρ ρ)) *
      weave (down (J α) ρ) (fun i => pulled z σ α.isLt.le (below ρ (down (J α) ρ) i)) := by
  have u := z.step α
  have a : ∀ i j, (z.stage α).m (ρ i) = (z.stage α).m (ρ j) →
      down (J α) ρ i = down (J α) ρ j :=
    fun i j d => name_eq.mpr (((u.inside (w.span.mem i)).1.symm.trans d).trans
      (u.inside (w.span.mem j)).1)
  rw [pulled_weave z σ α.isLt.le a,pulled,Route.Locus.entry,
    Sectional.block_mul (w.arg σ) (Sectional.confined_split
      (Route.confined_motion u.good (Trial.localize σ u.good))),w.motion u]
  rfl

end
end FastLDMI.DTree
