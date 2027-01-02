import NR15.Height.Preserved
import NR15.Height.Cuts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}

theorem erase_place (h : OnAxes L x) : OnAxes L (wipe x) := by
  rw [wipe_eq,sub_eq_add_neg,← neg_smul]
  exact h.add (OnAxes.unit.scale _)

theorem Preserved.lift (f : Preserved (cut m) α π p ρ B X w x)
    (d : Legal p s A) (a : Allowed p s j v) (o : ∀ i, s i % 2 = 1) (h : 0 < l)
    (r : v j = 1) (η : Option ℤ)
    (k : κ.Known m α.zone π p s l j v (B.trans (liftAt A j v r)))
    (u : Confined (B.trans (liftAt A j v r)) α.zone)
    (b : Blank (.stretchBy l α) H) (c : Pick α X) (g : Chosen κ cut α X)
    (z : Safe (.stretchBy l α) (B.trans (liftAt A j v r)) H ρ)
    (e : j ∈ α.zone) :
    ∃ t, Preserved η (.stretchBy l α) π (stretch p j l) ρ (B.trans (liftAt A j v r))
      X (w + earn (cut m) η (beginAt κ m) l) t := by
  rw [beginAt,k.base]
  by_cases r' : X = []
  · rw [r',(f.idle r').1,g.here k r']
    have y : earn none η (p j) l = 0 := by simp [earn,meet,gap]
    rw [y,zero_add]
    exact ⟨_,unit _ _ _ _ (α:=.stretchBy l α) u⟩
  refine ⟨wipe (liftAt A j v r x),?_,f.exact.raise c r' z b u,
    f.bound.earn d a o h r η,fun t => (r' t).elim⟩
  exact erase_place (WithinAxes.lifting e (Set.Subset.refl _) f.place)

theorem pair (c : Pick (.pair j i) X) (q : ∀ k ∈ ({j,i} : Set I), π k = p k)
    (θ : Option ℤ) (ρ : I → ℤ) :
    Preserved θ (.pair j i) π p ρ (LinearEquiv.refl F D) X 0 (term F X.reverse) := by
  cases c with
  | empty => exact unit _ _ _ _ (confined_id _ _)
  | full =>
    refine ⟨term_in (by simp [Structure.zone]),fun _ _ => rfl,?_,by simp⟩
    apply (Space.init F θ p _ (show Even [j,i].reverse.length from ⟨1,rfl⟩)).grow
    have := q j (by simp)
    have := q i (by simp)
    simp [budget,excess,weight]; omega


end NR15.Height
