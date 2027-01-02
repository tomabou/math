import NR15.Tier.TcSave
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

variable (safe : ∀ i, g.stage.level i = 1 → 0 < (h i).1 → t ≤ (h i).1)

include d safe in
theorem adjust (e : ¬(g.stage.level M.val = 2 ∧ ¬ Save.Fused g M))
    (a : g.toHead k = M) (b : 0 < (h k).2.1) :
    underPrice p h M.val k =
      underPrice (g.advance p t) (Save.record g x h t) M.val k := by
  have u : 0 < (h k).1 := Nat.pos_of_ne_zero (fun c => b.ne ((d k).head.mp c).symm)
  have s : g.stage.pin k = M.val := congrArg Subtype.val a
  have y := Save.stage_at g M k a
  rw [underPrice,underPrice,Guide.advance,g.speed,s,Save.record,a]
  by_cases f : Save.Fused g M
  · have l := y.trans f.1
    rw [ite_eq_left f,l]
    by_cases m : k = M.val
    · simp [Pile.resize,longer,m,show (h M.val).1 ≠ 0 by rw [← m];exact u.ne']
      <;> omega
    simp [Pile.resize,longer,m,Ne.symm m,u.ne'];omega
  have r : g.stage.level k ≠ 2 := fun m => e ⟨y.symm.trans m,f⟩
  rw [ite_eq_right f,Save.update,ite_eq_right r,ite_eq_right r]
  by_cases l : g.stage.level k = 1
  · have v := safe _ l u
    by_cases m : k = M.val
    · subst k
      simp [l,Pile.resize];omega
    simp [l,Pile.resize,m,Ne.symm m];omega
  have l₀ : g.stage.level k = 0 := by have := g.stage.max k;omega
  simp [l₀]

include d safe w in
theorem no_save (e : ¬(g.stage.level M.val = 2 ∧ ¬ Save.Fused g M)) :
    Short (g.advance p t) (Save.record g x h t) {k | g.toHead k = M} M.val := by
  have f : {i | g.toHead i = M} = {i | R.ofAxis i = R.ofAxis M.val} := by
    ext i
    have y : Wedge.home R M.val = M.val := (Recording.steady g M e _).mpr (g.held M)
    change g.toHead i = M ↔ R.ofAxis i = R.ofAxis M.val
    rw [← home_iff,y,Recording.steady g M e]
  have u := w (R.ofAxis M.val)
  have a₀ : R.hub (R.ofAxis M.val) = M.val :=
    (Recording.steady g M e _).mpr (g.held M)
  rw [← f,a₀] at u
  refine u.change ?_ (fun k t => adjust d safe e t)
  intro i l
  apply Same.congr
  rw [Save.record,show g.toHead i = M from l]
  split
  · rfl
  next b =>
    rw [Save.update,Save.stage_at g M _ l,ite_eq_right (fun r => e ⟨r,b⟩)]
    split <;> rfl

include d safe w y v z in
theorem record (M : g.Heads) :
    Short (g.advance p t) (Save.record g x h t) {k | g.toHead k = M} M.val := by
  by_cases b : g.stage.level M.val = 2 ∧ ¬Save.Fused g M
  · exact save d y v w z b.1 b.2
  exact no_save d w safe b

end NR15.TwinTree
