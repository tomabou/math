import NR15.Height.Potential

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

theorem two (θ : Option ℤ) (p : I → ℤ) (j : I) (h : 0 < l) (v : i ≠ k) :
    bill (lower θ l) (stretch p j l) [i,k] + meet θ (p j) l ≤
      weight (adjusted θ p) [i,k] := by
  rw [bill,stretch_eq _ _ _ _ _ v,adjust_sum,saving]
  have a := gain θ (p j) h
  have e := meet_bound θ (p j) l
  by_cases f : j = i
  · subst i
    simp only [true_or,ite_true,List.length_cons,List.length_nil,weight_cons,weight_nil,
      stretch,v,ite_false,add_zero,same]; omega
  by_cases g : j = k
  · subst k
    simp only [or_true,ite_true,List.length_cons,List.length_nil,weight_cons,weight_nil,
      stretch,f,ite_false,add_zero,same]; omega
  simp only [f,g,false_or,ite_false,List.length_cons,List.length_nil,ite_true,
    weight_cons,weight_nil,stretch,add_zero,same]; omega

theorem many (θ : Option ℤ) (p : I → ℤ) (j : I) (h : 0 < l) (m : X.Nodup)
    (b : 4 ≤ X.length) :
    bill (lower θ l) (stretch p j l) X + meet θ (p j) l ≤ weight (adjusted θ p) X := by
  rw [bill,stretch_weight _ _ _ m,adjust_sum]
  have e := (saving_bound (lower θ l) (stretch p j l) X).1
  have u := (meet_bound θ (p j) l).2
  have f := (levels θ p X).2
  have z : (0:ℤ) ≤ ((X.length:ℤ)-2)*(l-1) :=
    mul_nonneg (by omega) (by omega)
  split <;> nlinarith

theorem raised (θ : Option ℤ) (p : I → ℤ) (j : I) (h : 0 < l) (m : X.Nodup)
    (b : Even X.length) (e : X ≠ []) :
    bill (lower θ l) (stretch p j l) X + meet θ (p j) l ≤ weight (adjusted θ p) X := by
  by_cases f : 4 ≤ X.length
  · exact many θ p j h m f
  rw [Nat.even_iff] at b
  match X with
  | [] => contradiction
  | [i,k] => exact two θ p j h (by simpa using m)
  | [i] => simp at b
  | _::_::_::xs => simp only [List.length_cons] at b f; omega


end NR15.Height
