import NR15.Chart.Resume
import NR53.TieLabFeedFinal

/-! Track the arbitrary invertible two-by-two transformations returned
by the local repricer. Its archive may mix the same pair more than once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.PairGauge
open NR53 NR53.Branched Matrix Finset Skew
open Repair Repair.Actual Repair.Actual.Forest NR15.Chart
open scoped Classical
variable {F : Type} [Field F] {r p n : ℕ} {S : Selection r} {J : Selection p}
  {a : Layout p S n} {G B K : Matrix (Fin n) (Fin n) F} {A : Mat F r p}

def panel (a : Layout p S n) (G : Matrix (Fin n) (Fin n) F) (j : Fin p) : Cell F :=
  let x := a.leg (j,false)
  let y := a.leg (j,true)
  (G x x,G x y,G y x,G y y)

def Local (a : Layout p S n) (G : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, G i j ≠ 0 → i = j ∨ ∃ k b c, i = a.leg (k,b) ∧ j = a.leg (k,c)

theorem Local.dual (u : Local a G) : Local a Gᵀ := by
  intro i j h
  rcases u _ _ h with e|⟨k,b,c,q,v⟩
  · exact .inl e.symm
  exact .inr ⟨k,c,b,v,q⟩

theorem distinct (a : Layout p S n) (j : Fin p) : a.leg (j,false) ≠ a.leg (j,true) :=
  fun h => Bool.false_ne_true (congrArg Prod.snd (a.pair h))

theorem Local.row (u : Local a G) (j : Fin p) (b : Bool) (z : Fin n → F) :
    (G *ᵥ z) (a.leg (j,b)) =
    G (a.leg (j,b)) (a.leg (j,false))*z (a.leg (j,false)) +
    G (a.leg (j,b)) (a.leg (j,true))*z (a.leg (j,true)) := by
  let P : Finset (Fin n) := {a.leg (j,false),a.leg (j,true)}
  change (∑ i, G (a.leg (j,b)) i * z i) = _
  rw [← Finset.sum_subset (subset_univ P)]
  · dsimp only [P]
    rw [sum_pair (distinct a j)]
  intro i _ e
  suffices G (a.leg (j,b)) i = 0 by rw [this,zero_mul]
  by_contra l
  rcases u _ _ l with rfl|⟨k,c,d,h,rfl⟩
  · cases b <;> simp [P] at e
  have f := congrArg Prod.fst (a.pair h)
  change j = k at f
  subst k
  cases d <;> simp [P] at e


theorem Local.paired (u : Local a G) (z : Fin n → F) :
    (G *ᵥ z) ∘ a.leg = plane (panel a G) (z ∘ a.leg) := by
  funext ⟨j,b⟩
  rw [Function.comp_apply,u.row]
  cases b <;> rfl

theorem Local.flipped (u : Local a G) (z : Fin n → F) :
    (Gᵀ *ᵥ z) ∘ a.leg = plane (Chart.transpose ∘ panel a G) (z ∘ a.leg) :=
  u.dual.paired z

theorem Local.on (u : Local a G) {z : Fin n → F} (h : On a z) :
    On a (Gᵀ *ᵥ z) := by
  intro i l s
  by_contra v
  obtain ⟨j,g,v⟩ := vec_trace v
  rcases u.dual _ _ g with rfl|⟨k,b,c,e,_⟩
  · exact v (h _ l s)
  exact l _ e

theorem Local.multiply (u : Local a G) (B : Matrix (Fin n) (Fin n) F) (j : Fin p) :
    panel a (G*B) j = compose (panel a G j) (panel a B j) := by
  have h (b c : Bool) := u.row j b (fun i => B i (a.leg (j,c)))
  exact Prod.ext (h false false) (Prod.ext (h false true) (Prod.ext (h true false) (h true true)))

theorem det_compose (M N : Cell F) : det2 (compose M N) = det2 M * det2 N := by
  unfold det2 compose
  dsimp
  ring

theorem nonsingular (g : BasisMove a G) (j : Fin p) : det2 (panel a G j) ≠ 0 := by
  have l : Local a G := g.group
  have d := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp g.unit)
  have c := congrArg det2 (l.multiply G⁻¹ j)
  rw [d,det_compose] at c
  intro e
  rw [e,zero_mul] at c
  simp [panel,det2,(distinct a j),(distinct a j).symm] at c

theorem unchanged (s : ∀ i, G (a.unit i) = axis F (a.unit i)) (z : Fin n → F) :
    units a (G *ᵥ z) = units a z := by
  funext i
  by_cases hi : i ∈ S
  · simp [units,hi,Matrix.mulVec,s,axis]
  simp [units,hi]


theorem adjust {U : Change F p} (g : BasisMove a G)
    (s : ∀ i, G (a.unit i) = axis F (a.unit i)) (h : Balance (rewriteMat A U) J a B) :
    let u := correction_valid J (nonsingular g)
    Balance (rewriteMat A (U.thenUse (axes u))) J a (transport G B) := by
  intro u z m
  have l : Local a G := g.group
  have e := h _ (l.on m)
  rw [rewrite_mul,l.flipped] at e
  rw [rewrite_mul,Repair.transport,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,l.paired,unchanged s]
  let y := B *ᵥ (Gᵀ *ᵥ z)
  let v := coeff J (plane (Chart.transpose ∘ panel a G) (z ∘ a.leg)) (y ∘ a.leg)
  have q : coeff J (z ∘ a.leg) (plane (panel a G) (y ∘ a.leg)) = (axes u).vec v :=
    (plane_coeff (nonsingular g) _ _ _).symm
  change A *ᵥ U.vec.symm ((axes u).vec.symm
    (coeff J (z ∘ a.leg) (plane (panel a G) (y ∘ a.leg)))) + _ = _
  rw [q,LinearEquiv.symm_apply_apply]
  exact e

end NR15.Flag.PairGauge
