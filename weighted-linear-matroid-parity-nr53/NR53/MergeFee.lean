import NR53.InnerForm
import NR53.Related

/-! Local contraction and regrouping preserve the complete set of
real support costs for each trial, in both directions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
namespace Guide
variable (g : Guide E)
variable {P : H → FamilyOut F I} {s : I → ℤ} {z : I → F}
  {w b : ℤ} {x y : Ext F (I → F)}

def boss (k : H) : g.Heads := g.toHead (R.hub k)

theorem boss_axis (i : I) : g.boss (R.ofAxis i) = g.toHead i :=
  Subtype.ext (g.together (R.own _))

theorem boss_iff (k : H) (l : g.Heads) :
    g.boss k = l ↔ E.together (R.ofAxis l.val) k := by
  have h : l = g.toHead l.val := Subtype.ext l.property.symm
  conv_lhs => rhs; rw [h]
  rw [eq_comm,Subtype.ext_iff]
  change g.stage.pin l.val = g.stage.pin (R.hub k) ↔ _
  rw [g.joined,point,point,g.group,R.own]

theorem covers (h : ∀ k, Located (P k) {i | R.ofAxis i = k}) (l : g.Heads) :
    Located (grouped P g.boss l) {i | g.toHead i = l} := by
  intro w b x y m
  exact Join.place m (fun k u _ _ _ _ v => (h _ v).more (by
    intro i e
    change R.ofAxis i = k at e
    change g.toHead i = l
    rw [← g.boss_axis,e]; exact u))

def contract (h : Alt B) (x : Ext F (I → F)) :=
  Wedge.push g.forward ((matrixForm (g.internal_alt h)).C x)

theorem separates (h : Alt B) : Separates g.toHead (g.contract h) := by
  constructor
  · simp [contract,Form.one]
  · intro l x z a b
    unfold contract
    rw [a.factor b,map_mul]
    intro i e j u
    rw [matrix_at,internal,of_apply,ite_eq_right]
    exact fun v => u ((show g.toHead j = g.toHead i from Subtype.ext v.symm).trans e)

theorem local_contract (h : Alt B) (l : g.Heads)
    (m : OnAxes {i | g.toHead i = l} x) :
    g.contract h x = Wedge.push g.forward ((matrixForm h).C x) := by
  unfold contract
  congr 1
  apply m.form_eq
  intro i a j d
  have e : g.toHead i = g.toHead j := (show g.toHead i = l from a).trans
    (show g.toHead j = l from d).symm
  rw [matrix_at,internal,of_apply,matrix_at]
  exact ite_eq_left (congrArg Subtype.val e)

theorem costs (h : Alt B) (c z : I → F) {Q : g.Heads → FamilyOut F I}
    (r : ∀ k, Located (P k) {i | R.ofAxis i = k}) (d : Central P)
    (a : ∀ k, Related (grouped P g.boss k) (Q k) (g.contract h)) :
    Costs (Join Q Set.univ) (matrixForm (g.outside_alt h)) (g.pullRow c) (g.pullRow z) =
      Costs (Join P Set.univ) (matrixForm h) c z := by
  have e := ((g.separates h).joins (g.covers r) a Set.univ).group d
  have v {w b x y} (j : Join P Set.univ w b x y) :
      tested (matrixForm (g.outside_alt h)) (g.pullRow c) (g.pullRow z)
        (g.contract h x) = tested (matrixForm h) c z x :=
    g.global_test h c z (j.place (fun k _ _ _ _ _ q => (r k q).more (Set.subset_univ _)))
  funext w; apply propext
  constructor
  · rintro ⟨b,x,y,j,m⟩
    obtain ⟨u,⟨d,t,i⟩,rfl⟩ := (e w x).mp ⟨_,_,j⟩
    exact ⟨d,u,t,i,by rwa [← v i]⟩
  · rintro ⟨b,x,y,j,m⟩
    obtain ⟨d,t,i⟩ := (e w (g.contract h x)).mpr ⟨_,⟨_,_,j⟩,rfl⟩
    exact ⟨d,_,t,i,by rwa [v j]⟩

end Guide
end NR53.Skew.Hubs
