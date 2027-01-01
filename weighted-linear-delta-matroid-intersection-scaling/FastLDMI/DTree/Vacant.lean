import FastLDMI.DTree.Climb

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

/-! # Unmarked components preserve the empty exposed support -/

variable {d : t ≤ k} {G : W → I} {α : Fin k}

def volume (s : Traverse.Entry V K) : ℕ :=
  match s.frame with
  | none => 0
  | some _ => 1

def Vacant (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V) :=
  portion Route.debit J t ρ = 0 ∧
  Same (graph ∅ 0) (pulled z σ d ρ * graph ∅ (0 : Matrix W W K))

theorem Vacant.faced (u : Vacant z σ d ρ) : Faced z σ d ρ ∅ (graph ∅ 0) := by
  have p : amount z ρ t ∅ = score ((z.stage t).q ∘ ρ) ∅ := by
    rw [amount,score_eq,u.1]; simp [cost]
  rw [Faced,p]
  exact ⟨u.2.plane (coord_plane _),(coord_layer _ _).change u.2 (.refl _)⟩

theorem Vacant.zero (p : Slice (z.stage 0) ρ h) (σ : V ≃ Fin m) :
    Vacant z σ (Nat.zero_le k) ρ := by
  rw [Vacant,pulled_zero _ _ _ p.span.inj,portion_zero]
  exact ⟨rfl,slide_empty ⟨fun _ => z.alt.diag _,fun _ _ => z.alt.skew _ _⟩⟩

theorem Vacant.skip (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (u : Vacant z σ α.isLt.le ρ) :
    Vacant z σ α.isLt ρ := by
  rw [Vacant,pulled_skip p σ n,p.portion n]
  exact u

theorem Vacant.join (grouped : ∀ i j, (z.stage t).m (ρ i) = (z.stage t).m (ρ j) → G i = G j)
    (p : ∀ i, Vacant z σ d (below ρ G i)) : Vacant z σ d ρ := by
  refine ⟨?_,?_⟩
  · rw [portion_split _ _ _ _ G]
    exact sum_eq_zero (fun i _ => (p i).1)
  let R := fun i => pulled z σ d (below ρ G i)
  rw [← pulled_weave _ _ _ grouped]
  refine (Bundle.coordinate G ∅).symm.trans
    ((Bundle.same (fun _ => coord_plane _) ?_).trans (Bundle.weave_coord G R ∅))
  intro i
  rw [show cut G i ∅ = ∅ by ext; simp]
  exact (p i).2

omit [Fintype V] [DecidableEq V] [Field K] in
theorem frame_zero (e : volume s = 0) : s.frame = none := by
  cases p : s.frame
  · rfl
  simp [volume,p] at e

theorem Vacant.up (w : Warp (J α) ρ o h) (p : (J α).frame = none)
    (u : Vacant z σ α.isLt.le ρ) : Vacant z σ α.isLt ρ := by
  have k := z.step α
  have y : Route.debit (J α) = 0 := by simp [Route.debit,k.same_origin p]
  have v : (arrow (J α) ρ o h).change = 1 := by
    rw [arrow,p]
    change turn K {h} * (slide 0 * Polar.basis 1) * turn K {o} = 1
    rw [w.center k p,slide_zero,basis_one,Matrix.one_mul,Matrix.mul_one,turn_twice]
  rw [Vacant,w.folded z σ,v,Matrix.one_mul,w.portion,u.1,y,zero_add]
  exact ⟨rfl,(Port.empty_fuse (w.alt k) (w.ready k).unit).trans (u.2.map _)⟩

omit [Fintype V] [DecidableEq W] [Field K] in
theorem portion_child {v : Traverse.Entry V K → ℕ} (e : portion v J t ρ = 0)
    (G : W → I) (i : I) : portion v J t (below ρ G i) = 0 := by
  rw [portion_split _ _ _ _ G] at e
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e i (mem_univ _)

theorem vacant (p : Slice (z.stage t) ρ h) (σ : V ≃ Fin m) (d : t ≤ k)
    (e : portion volume J t ρ = 0) : Vacant z σ d ρ := by
  induction t generalizing W with
  | zero => exact Vacant.zero p σ
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    have u := z.step α
    by_cases n : ρ h = (J α).item.hub
    · obtain ⟨o,w⟩ := p.exposed u n
      obtain ⟨_,_,_,_,_,_,b,_⟩ := w.old u
      obtain ⟨a,s⟩ := b.low.heads (w.outer u)
      rw [w.portion] at e
      apply Vacant.up w (frame_zero (show volume (J α) = 0 by omega))
      apply Vacant.join (w.grouped z)
      intro i
      exact ih (w.child u s i) α.isLt.le (portion_child (show portion volume J α.val ρ = 0 by exact (Nat.add_eq_zero_iff.mp e).1) _ i)
    rw [p.portion n] at e
    exact Vacant.skip p n (ih (p.skip u n) α.isLt.le e)

end
end FastLDMI.DTree
