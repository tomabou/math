import NR15.Trace.Replay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a b root mate : Fin n → Fin n}
  {A B : Matrix (Fin n) (Fin n) F} {y : Fin n → F}
  {u : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {σ : Fin n → ℕ}

set_option maxHeartbeats 800000
structure Model (X : Cabinet F) (mate : Fin n → Fin n) (σ : Fin n → ℕ)
    (U : Axes F root) (T : Board F (Fin n) E V) (A B : Matrix (Fin n) (Fin n) F) : Prop where
  out : ∀ y, U.cov y = replay X mate σ y
  carries : ∀ x, Carries T B (U.vec x) (U.cov (A *ᵥ x))

theorem base (_v : Level.Sound n X) (q : Slice X σ h a)
    (z : ∀ i, (h i).2.1 = 0) (m : Settlement A root s p h a B u) :
    Together X root ∧ ∃ U : Axes F root, Model X mate σ U (Board.initial F s p) A B := by
  obtain ⟨e,_⟩ := m.view.base_eq z m.clean
  subst A
  refine ⟨fun i k y => ?_,Axes.one F root,?_,fun x => start s p B x⟩
  · rw [at_base q z,at_base q z,q.uniform _ _ (m.view.covers _ _ y)]
  intro y
  funext i
  have e : countAt X σ i = 0 := by rw [countAt,at_base q z];omega
  rw [replay,e]
  rfl

theorem lift (v : Level.Sound n X) (w : Mates root mate)
    (e : Evolution F γ root s h a p T D g)
    (q : Slice X σ h a) (m : Settlement A root s p h a B u) :
    Together X root ∧ ∃ U : Axes F root, Model X mate σ U T A B := by
  induction e generalizing B u σ with
  | base z _ => exact base v q z m
  | @fresh E V _ _ _ h a p j d P t T D g r _ wide _ ih =>
    obtain ⟨_,b⟩ := m.prior r.branch
    obtain ⟨l,U,y⟩ := ih (q.pull v (opening r.fixed r.branch)) b
    refine ⟨l,U,fun x => ?_,fun x => ?_⟩
    · rw [y.out]
      funext i
      rw [replay,replay,no_step v q wide]
    exact ((y.carries x).install).build m.alt _ _ _ _
  | @again E V _ _ _ h a p j d P t T D g e r _ label z ih =>
    obtain ⟨_,b⟩ := m.prior r.branch
    obtain ⟨l,U,y⟩ := ih (q.pull v (opening r.fixed r.branch)) b
    obtain ⟨_,_,s⟩ := sound r
    refine ⟨l,U,fun x => ?_,fun x => ?_⟩
    · rw [y.out]
      funext i
      rw [replay,replay,no_step v q (reused_wide r label)]
    exact ((y.carries x).install).reuse s.fits.alt m.alt (pivot_zero r) z.top _
  | @reset E V _ _ _ h a p j d P t T D g r _ tiny z ih =>
    obtain ⟨_,b⟩ := m.prior r.branch
    obtain ⟨l,U,y⟩ := ih (q.pull v (opening r.fixed r.branch)) b
    obtain ⟨_,_,s⟩ := sound r
    have b₀ : ∀ i, PlateUse.scalar a j d i ≠ 0 → root i = root j :=
      fun i e => z.mates i (inside r i e)
    have z' : (placed T a j d).SimplePart root a _ j :=
      ⟨z.pure,z.mates,z.two,z.same,z.signed⟩
    refine ⟨l,U.thenUse (turn (pivot_zero r) b₀),fun x => ?_,fun x => ?_⟩
    · change dual j _ (U.cov x) = _
      rw [y.out,advance v q r tiny w l]
    exact ((y.carries x).install).reset s z' m.alt (pivot_zero r) (inside r) _

end NR15.Trace
