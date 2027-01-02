import NR53.PortFamily
import NR53.PairWord

/-! Reading two isolated ends reduces to removing one external coordinate and one copy of the source. All formulas are characteristic-free. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Module Skew Skew.Hubs Wedge
variable {F U H : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {p s : Fin n → ℤ} {Z : Finset (Fin n)}
  {S T : Set H} {w u : ℤ} {x y : Ext F (Fin n → F)}

def leafPair (F : Type) [Field F] (m : Fin n → Fin n) (i : Fin n) :=
  basisElt F (m i) * basisElt F i

def axisCut (z : Fin n → F) := cut (dotProductEquiv F (Fin n) z)

theorem axisCut_one (z : Fin n → F) (i : Fin n) :
    axisCut z (basisElt F i * x) = z i • x - basisElt F i * axisCut z x := by
  rw [axisCut,basisElt,cut_gen,dotProductEquiv_apply_apply,dot_axis]

theorem axisCut_none {A : Set (Fin n)} (a : OnAxes A x) {z : Fin n → F}
    (h : ∀ i ∈ A, z i = 0) : axisCut z x = 0 := by
  rw [axisCut,a.cut_eq (g:=0),map_zero,LinearMap.zero_apply]
  intro i e
  rw [dotProductEquiv_apply_apply,dot_axis,h i e]; rfl

theorem via_gate (B : Form F (Fin n → F)) (c : Fin n → F) (i : Fin n) (x : Ext F (Fin n → F)) :
    tested B c (axis F i) x = -vac (B.C (axisCut c (axisCut (axis F i) x))) := by
  rw [tested_eq,cut_swap,map_neg,axisCut,axisCut,B.C_cut,B.C_cut]

theorem peel_gate (h : m i ≠ i) (t : axisCut (axis F i) x = 0)
    (c : Fin n → F) (z : c (m i) = 0) (B : Form F (Fin n → F)) :
    tested B c (axis F i) (leafPair F m i * x) =
      -vac (B.C (basisElt F (m i) * axisCut c x)) := by
  rw [via_gate,leafPair,mul_assoc,axisCut_one,axisCut_one,t,
    show axis F i (m i) = 0 from Pi.single_eq_of_ne h _,
    show axis F i i = 1 by simp [axis],zero_smul,one_smul,mul_zero,sub_zero,zero_sub,
    map_neg,axisCut_one,z,zero_smul,zero_sub,neg_neg]

theorem dummy_vanish (h : AllGates D f) (v : f i) (x : Ext F (Fin n → F)) :
    vac ((matrixForm D.form).C (basisElt F i * x)) = 0 := by
  have z : D.B i = 0 := funext (h.silent _ v)
  rw [basisElt,Form.expand,dual_axis,z,map_zero,map_zero,LinearMap.zero_apply,
    add_zero,map_mul,vac_gen,zero_mul]

theorem vanish_left (h : AllGates D f) (v : f i) (a b : Fin n) (x : Ext F (Fin n → F)) :
    vac ((matrixForm D.form).C
      (basisElt F a * (basisElt F b * (basisElt F i * x)))) = 0 := by
  have c : basisElt F b * basisElt F i = -(basisElt F i * basisElt F b) := gen_swap _ _
  have d : basisElt F a * basisElt F i = -(basisElt F i * basisElt F a) := gen_swap _ _
  rw [← mul_assoc (basisElt F b),c,neg_mul,mul_assoc,mul_neg,← mul_assoc,d,neg_mul,
    neg_neg,mul_assoc,dummy_vanish h v]

/-! An isolated temporary part is an actual two-axis leaf. In particular the source is zero on every real mate and on every ordinary part. -/
section

structure Auxiliary (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (f : Fin n → Prop)
    (m : Fin n → Fin n) (p s : Fin n → ℤ) : Prop where
  shape : Skew.Hubs.Shape R p s P
  odd : ∀ i, s i % 2 = 1
  gates : AllGates D f
  head : ∀ i, f i → R.hub (R.ofAxis i) = i
  single : ∀ i, f i → SingleGate R (R.ofAxis i) (m i)
  straight : ∀ i, f i → P (R.ofAxis i) = leaves R p s (R.ofAxis i)

def duty (p : Fin n → ℤ) (m : Fin n → Fin n) (i : Fin n) := p (m i) + p i

namespace Auxiliary
variable (a : Auxiliary R P f m p s)
include a

theorem separate (h : f i) : m i ≠ i := by
  have e := (a.single _ h).mate.2
  rwa [a.head i h] at e

theorem free (h : f i) : ¬f (m i) := by
  intro v
  have e := a.head _ v
  rw [(a.single _ h).mate.1,a.head i h] at e
  exact a.separate h e.symm

theorem charged (h : f i) :
    Wedge.Raw (P (R.ofAxis i)) (duty p m i) (leafPair F m i) := by
  rw [a.straight _ h,leaves,a.head i h]
  exact ⟨_,_,Or.inr ⟨m i,(a.single i h).mate.1,a.separate h,rfl,rfl,rfl,rfl⟩⟩

theorem price (h : f i) (q : Wedge.Raw (P (R.ofAxis i)) w x) (e : ¬(w = 0 ∧ x = 1)) :
    w = duty p m i ∧ x = leafPair F m i := by
  rw [a.straight _ h,leaves,a.head i h] at q
  obtain ⟨b,y,d⟩ := q
  rcases d with ⟨l,_,t,_⟩|⟨j,v,u,rfl,_,rfl,_⟩
  · exact (e ⟨l,t⟩).elim
  change R.ofAxis j = R.ofAxis i at v
  obtain ⟨k,rfl⟩ := (R.cover j).resolve_left (by rwa [v,a.head i h])
  rw [(a.single _ h).only k v]
  exact ⟨rfl,rfl⟩

theorem no_source (g : Wedge.Raw (Join P (others R f)) w x) : axisCut D.c x = 0 := by
  obtain ⟨_,_,t⟩ := g
  have u : OnAxes {i | ¬f i} x := by
    apply t.place
    intro k o u d x y h
    apply (a.shape.place k h).more
    intro i v c
    change R.ofAxis i = k at v
    exact o (by rw [← v,a.head i c];exact c)
  exact axisCut_none u a.gates.offGate

theorem absent (g : Wedge.Raw (Join P S) w x) (v : R.ofAxis i ∉ S) :
    axisCut (axis F i) x = 0 := by
  obtain ⟨_,_,t⟩ := g
  have u : OnAxes {j | j ≠ i} x := by
    apply t.place
    intro k o u d x y h
    apply (a.shape.place k h).more
    intro j b e
    change R.ofAxis j = k at b
    exact v (by rwa [← e,b])
  exact axisCut_none u (fun _ e => Pi.single_eq_of_ne e _) 

end Auxiliary

end

end NR53.Front
