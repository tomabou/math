import NR15.Tier.XbStep
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}

theorem bounds (w : Drift k h g) : g.2.1 ≤ h.2.1+1 ∧ h.2.1 ≤ g.2.1+1 := by
  cases w <;> simp only [Pile.resize,Pile.add,Pile.pop] <;> omega

theorem both (w : Look A z P₀) (e : ∀ a, TrueDepth (piles n z a)) :
    Flow z (hopBack z) n ∧ Flow (hopBack z) z n := by
  have u : Flow z (hopBack z) n := by
    refine ⟨fun i => (bounds (hop w i (e i))).1,fun i _ => hop_pointer w i (e i),?_⟩
    intro i j h
    apply shared_shift w
    rcases h with v|v
    · exact Subtype.ext (w.guide.together ((prior w.state).mp v.symm))
    exact w.within_group ((next_split w).mp v.symm)
  refine ⟨u,fun i => (bounds (hop w i (e i))).2,
    fun i k y a => (u.base i k a y).symm,?_⟩
  intro i j h
  have q := u.both i j h.symm
  have := q.sizes
  exact ⟨by omega,q.after,q.prev⟩

structure Paths (n : ℕ) (z y : Cabinet F) (i : Fin n) (a : ℤ) : Prop extends
    Retained (piles n z i) (piles n y i) (pinOf z i) (pinOf y i) a where
  synced : ∀ k t, Tick (piles n z i) k t → t + a < Repair.length (piles n y i) →
    ∀ j l, Aligned z i j k l ↔ Aligned y i j k l

theorem Paths.refl (n : ℕ) (z : Cabinet F) (i : Fin n) : Paths n z z i 0 :=
  ⟨Retained.refl _ _,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem Paths.trans {y : Cabinet F} (r : Paths n z y i a) (s : Paths n y z' i b) :
    Paths n z z' i (a+b) := by
  refine ⟨r.toRetained.trans s.toRetained,?_⟩
  intro k t j e
  have := s.cost;have := r.pos
  have h : t + a < Repair.length (piles n y i) := by omega
  exact fun _ _ => (r.synced k t j h _ _).trans
    (s.synced k t (r.tick k t j h).1 (by omega) _ _)

theorem Paths.along (u : Flow z z' n) (v : Flow z' z n) (r : Trace n z z' i a) :
    Paths n z z' i a :=
  ⟨r,fun k t g e _ _ => ⟨fun p => u.forward p (r.tick k t g e).1.range,
    fun p => v.forward p g.range⟩⟩

end NR15.Watch
