import NR15.Trace.Read
import NR15.Tier.WireFinish

/-! Simultaneous recovery of the model at original and exposed
ports. A change in the numerator of a port can occur only at a
two-axis reset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a b root mate : Fin n → Fin n}
  {A B : Matrix (Fin n) (Fin n) F} {y : Fin n → F}
  {u : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {σ : Fin n → ℕ}

set_option maxHeartbeats 1400000 in
theorem through (v : Level.Sound n X) (w : Mates root mate)
    (e : Evolution F γ root s h a p T D g)
    (q : Slice X σ h a) (m : Settlement A root s p h a B u) :
    Together X root ∧ ∃ (U : Axes F root) (R : Fin n → V → F), Model X mate σ U T A B ∧
      Wire.Trace T root a A B u R ∧
      ∀ i, R i ∘ T.names.first = U.vec (axis F i) := by
  induction e generalizing B u σ with
  | base z e =>
    obtain ⟨r,_⟩ := m.view.base_eq z m.clean
    have c : u = axis F := by
      funext i
      cases m.view.here i with
      | leaf _ _ _ _ q => exact q i rfl
      | node _ _ _ q =>
        have t := q.exists_at i rfl
        rw [z] at t
        omega
    subst A u
    refine ⟨(base (mate:=mate) v q z m).1,Axes.one F root,axis F,⟨?_,fun x => start s p B x⟩,
      Wire.Trace.start _ _ _ _ _,fun _ => rfl⟩
    intro y
    funext i
    have h : countAt X σ i = 0 := by rw [countAt,at_base q z];omega
    rw [replay,h]
    rfl
  | @fresh E V _ _ _ h a p j d P t T D g r _ wide _ ih =>
    obtain ⟨_,b,eq⟩ := m.map_prior r.branch
    have o := opening r.fixed r.branch
    obtain ⟨l,U,R,y,z,_e⟩ := ih (q.pull v o) b
    have a₀ := z.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
      ((congrArg a t).trans (o.parent k)))
    have tr := a₀.warm (C:=PlateUse.block a j d) (L:=singleShear j (PlateUse.scalar a j d) B) rfl
    obtain ⟨_,_,s⟩ := sound r
    refine ⟨l,U,_,⟨fun x => ?_,fun x => ?_⟩,tr.fresh s (r.branch.shears (m.sign _)) eq m.alt t,_e⟩
    · rw [y.out]
      funext i
      rw [replay,replay,no_step v q wide]
    exact ((y.carries x).install).build m.alt _ _ _ _
  | @again E V _ _ _ h a p j d P t T D g e r _ label z ih =>
    obtain ⟨_,b,eq⟩ := m.map_prior r.branch
    have o := opening r.fixed r.branch
    obtain ⟨l,U,R,y,τ,_e⟩ := ih (q.pull v o) b
    have a₀ := τ.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
      ((congrArg a t).trans (o.parent k)))
    have tr := a₀.warm (C:=PlateUse.block a j d) (L:=singleShear j (PlateUse.scalar a j d) B) rfl
    obtain ⟨_,_,s⟩ := sound r
    have z' : (placed T a j d).Reusable D a j e := ⟨z.top,z.central,z.sites⟩
    refine ⟨l,U,_,⟨fun x => ?_,fun x => ?_⟩,tr.reuse s (r.branch.shears (m.sign _))
      eq m.alt (pivot_zero r) z' t,?_⟩
    · rw [y.out]
      funext i
      rw [replay,replay,no_step v q (reused_wide r label)]
    · exact ((y.carries x).install).reuse s.fits.alt m.alt (pivot_zero r) z.top _
    intro i
    rw [← _e i]
    funext k
    apply Wire.off
    change T.names.first k ≠ T.port j
    rw [z.top]
    simp [Names.first,Names.extra]
  | @reset E V _ _ _ h a p j d P t T D g r _ tiny z ih =>
    obtain ⟨_,b,eq⟩ := m.map_prior r.branch
    have o := opening r.fixed r.branch
    obtain ⟨l,U,R,y,τ,_e⟩ := ih (q.pull v o) b
    have a₀ := τ.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
      ((congrArg a t).trans (o.parent k)))
    have tr := a₀.warm (C:=PlateUse.block a j d) (L:=singleShear j (PlateUse.scalar a j d) B) rfl
    obtain ⟨_,_,s⟩ := sound r
    have b₀ : ∀ i, PlateUse.scalar a j d i ≠ 0 → root i = root j :=
      fun i e => z.mates i (inside r i e)
    have z' : (placed T a j d).SimplePart root a _ j :=
      ⟨z.pure,z.mates,z.two,z.same,z.signed⟩
    refine ⟨l,U.thenUse (turn (pivot_zero r) b₀),_,⟨fun x => ?_,fun x => ?_⟩,
      tr.reset s (r.branch.shears (m.sign _)) eq m.alt (pivot_zero r) z' t,?_⟩
    · change dual j _ (U.cov x) = _
      rw [y.out,advance v q r tiny w l]
    · exact ((y.carries x).install).reset s z' m.alt (pivot_zero r) (inside r) _
    intro i
    let c := PlateUse.scalar a j d
    let S := placed T a j d
    have k : embed S.port c ⬝ᵥ R i = c ⬝ᵥ (R i ∘ S.names.first) := by
      rw [Wire.Trace.embed_value]
      apply sum_congr rfl
      intro k _
      by_cases b : c k = 0
      · rw [b,zero_mul,zero_mul]
      simp only [Function.comp_apply,z'.port s (inside r k b),S]
    change Wire.Trace.lifted S j c R i ∘ S.names.first = Wire.act j c (U.vec (axis F i))
    rw [← _e i]
    funext k'
    rw [Function.comp_apply,Wire.Trace.lifted,Wire.act,Wire.act,k]
    have x : S.port j = S.names.first j := z'.port s (i:=j) rfl
    rw [x]
    simp [axis,Names.first,Pi.single_apply,S,placed,Board.install]

end NR15.Tier.Study
