import NR15.Lith.Blend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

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
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}

def Tested (f : D →ₗ[F] F) (α : Structure I) (π : I → ℤ) :=
  ∀ Z, Pick α Z → weight π Z ≤ 0 → f (term F Z.reverse) = 0

def Quiet (f : D →ₗ[F] F) (α : Structure I) (π p s : I → ℤ) (B : Op) (X : List I) :=
  ∀ x, OnAxes α.zone x → ∀ w b, w ≤ weight π X → b % 2 = 0 →
    Exposure p s w b (B (term F X.reverse * x)) 0 → f x = 0

theorem Synth.real (g : Built b₀ α π p s P B) (h : Synth P w b x y)
    (e : Tested f α π) (c : w ≤ 0) :
    ∃ u, OnAxes α.zone u ∧ Exposure p s w b (B u) y ∧ f u = 0 := by
  suffices ∀ r : D × D, r ∈ Submodule.span F {z : D × D | P w b z.1 z.2} →
      ∃ u, OnAxes α.zone u ∧ Exposure p s w b (B u) r.2 ∧ f u = 0 ∧ B u = r.1 by
    obtain ⟨z,d,u,v,_⟩ := this (x,y) h
    exact ⟨z,d,u,v⟩
  intro r t
  induction t using Submodule.span_induction with
  | mem r m =>
    have v : P w b r.1 r.2 := m
    obtain ⟨Z,o,i,_,q⟩ := (g.reads w b r.1).mp ⟨_,v⟩
    refine ⟨_,term_in (fun k m => o.belongs k (List.mem_reverse.mp m)),?_,
      e Z o (i.trans_le c),q.symm⟩
    rw [← q]
    exact (g.good.sound.bound v).1
  | zero => exact ⟨0,.zero,by rw [map_zero];exact .zero,map_zero _,map_zero _⟩
  | add _ _ _ _ l r =>
    obtain ⟨a,o,d,v,q⟩ := l
    obtain ⟨a',o',d',v',q'⟩ := r
    exact ⟨_,o.add o',by rw [map_add];exact d.add d',
      by rw [map_add,v,v',add_zero],by rw [map_add,q,q'];rfl⟩
  | smul k _ _ l =>
    obtain ⟨a,o,d,v,q⟩ := l
    exact ⟨_,o.scale k,by rw [map_smul];exact d.scale k,
      by rw [map_smul,v,smul_zero],by rw [map_smul,q];rfl⟩

theorem Quiet.pass (a : Quiet f α π p s B []) (e : Tested f α π)
    (g : Built b₀ α π p s P B) (r : Realizes p s P (stars F j L))
    (o : OnAxes α.zone x) (v : Exposure p s w b (B x) y) (q : y ∈ Submodule.span F (stars F j L))
    (c : w ≤ 0) (d : b % 2 = 0) : f x = 0 := by
  obtain ⟨_,k⟩ := tight r v q
  obtain ⟨z,l,t,u⟩ := k.real g e c
  have w' := v.sub t
  rw [sub_self,← map_sub] at w'
  have m := a _ (o.sub l) w b c d (by simpa only [List.reverse_nil,term,word,one_mul] using w')
  rwa [map_sub,u,sub_zero] at m


end NR15.Lith
