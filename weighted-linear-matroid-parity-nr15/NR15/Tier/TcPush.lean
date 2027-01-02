import NR15.Tier.TcSeen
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

theorem push (l : g.stage.level M.val = 2) (e : ¬Save.Fused g M)
    (a : g.toHead k = M) : Save.record g x h t k =
    Pile.add (h k) t (Wedge.home R k).val (g.coeff k) x k.val := by
  rw [Save.record,a,ite_eq_right e,Save.update,Save.stage_at g M _ a,ite_eq_left l]

theorem rewind (l : g.stage.level M.val = 2) (e : ¬Save.Fused g M)
    (a : g.toHead k = M) :
    underPrice (g.advance p t) (Save.record g x h t) M.val k = p k := by
  have s : g.stage.pin k = M.val := congrArg Subtype.val a
  have r := (Save.stage_at g M k a).trans l
  rw [underPrice,push l e a,Guide.advance,g.speed,r,s]
  by_cases q : k = M.val
  · simp [q,Pile.add]
  simp [q,Ne.symm q,Pile.add]

include d y v w z in
theorem single_push (l : g.stage.level M.val = 2) (e : ¬Save.Fused g M)
    (u : duo {k | g.toHead k = M} M.val j) :
    Unary (g.advance p t) (Save.record g x h t) {k | g.toHead k = M} M.val := by
  have a := pinned u ((g.hot _).mp l) y v
  have f (k) (b : g.toHead k = M) : Wedge.home R k = M.val :=
    (congrArg R.hub ((same u _).mp b)).trans a
  have q : g.coeff M.val = 0 := by
    have s : g.point M.val = M.val :=
      (show g.point M.val = g.stage.pin M.val from (ite_eq_left ((g.hot _).mp l)).symm).trans
        (congrArg Subtype.val (g.held M))
    simp [Guide.coeff,s]
  have b : g.coeff j ≠ 0 := by
    intro m
    apply e
    refine ⟨l,fun k t => ⟨f k t,?_⟩⟩
    rcases u.2.2.2 _ t with rfl|rfl
    · exact q
    exact m
  have c : p M.val = p j := by rw [z j b,show g.stage.pin j = M.val from
      congrArg Subtype.val (show g.toHead j = M from u.2.1)]
  have prev : Short p h {k | g.toHead k = M} M.val := by
    have m := w (R.ofAxis M.val)
    rw [a] at m
    rwa [show {k | g.toHead k = M} = {k | R.ofAxis k = R.ofAxis M.val} from
      Set.ext (fun k => same u k)]
  have old (k) (m : g.toHead k = M) := prev.fresh u c (d _) _ m
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k m
    rw [push l e m]
    change (h k).2.1+1 = 1
    rw [old _ m]
  · intro k m
    rw [push l e m,Pile.top_add]
    exact congrArg Fin.val (f _ m)
  · intro k m
    rw [push l e m,Pile.top_add]
    exact (d k).head.mpr (old _ m)
  · rw [push l e (g.held M),Pile.top_add];exact q
  intro k m
  rw [rewind l e m,rewind l e (g.held M)]
  rcases u.2.2.2 k m with rfl|rfl
  · rfl
  exact c.symm

end NR15.TwinTree
