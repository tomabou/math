import NR15.Tier.TcPush
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.TwinTree
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : ℕ}
variable {M : g.Heads} {x : Front.Data F} {t : ℕ}
  (d : ∀ i, TrueDepth (h i)) (y : E.Visible) (v : Prefer g) (w : Forest R p h)
  (z : ∀ i, g.coeff i ≠ 0 → p i = p (g.stage.pin i))

include d y v w z in
theorem save (l : g.stage.level M.val = 2) (e : ¬Save.Fused g M) :
    Short (g.advance p t) (Save.record g x h t) {k | g.toHead k = M} M.val := by
  have cells (j i) : i ∈ childAt (Save.record g x h t) {i | g.toHead i = M} j ↔
      g.toHead i = M ∧ Wedge.home R i = j := by
    refine and_congr_right fun w => ?_
    rw [push l e w,Pile.top_add,Fin.val_inj]
  have group (j) (r : (childAt (Save.record g x h t) {i | g.toHead i = M} j).Nonempty) :
      R.hub (R.ofAxis j) = j ∧ E.together (R.ofAxis M.val) (R.ofAxis j) ∧
        childAt (Save.record g x h t) {i | g.toHead i = M} j = {k | R.ofAxis k = R.ofAxis j} := by
    obtain ⟨i,y⟩ := r
    obtain ⟨a,u⟩ := (cells j i).mp y
    subst j
    unfold Wedge.home
    rw [R.own]
    refine ⟨rfl,Guide.into.mp a,?_⟩
    ext k
    rw [cells]
    unfold Wedge.home
    have eq : R.hub (R.ofAxis k) = R.hub (R.ofAxis i) ↔ R.ofAxis k = R.ofAxis i :=
      ⟨fun z => by simpa only [R.own] using congrArg R.ofAxis z,congrArg R.hub⟩
    rw [eq]
    exact and_iff_right_of_imp (fun d => (Subtype.ext (g.together d)).trans a)

  refine .tall (g.held M) (fun i r => by rw [push l e r];exact Nat.succ_pos _)
    (fun j u => single_push d y v w z l e u) ?_
  intro j r
  obtain ⟨a,_,b⟩ := group j r
  have u := w (R.ofAxis j)
  rw [a,← b] at u
  refine u.equal ?_ ?_ ?_
  · intro k f
    rw [lower,push l e ((cells j k).mp f).1]
    exact Same.full (Pile.previous ..)
  · intro k f
    exact (rewind l e ((cells j k).mp f).1).symm
  intro k f
  rw [lower,push l e ((cells j k).mp f).1]
  exact (Pile.previous ..).len

end NR15.TwinTree
