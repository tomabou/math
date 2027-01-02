import NR15.Flag.RTLevels

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

def adjust (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (i : I) := 5*p i - rebate S a (p i)
def charge (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (X : List I) :=
  if X.length = 2 then weight (adjust S a p) X else 5*weight p X

theorem charge_bounds (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (X : List I) :
    5*weight p X - 4*S.card ≤ charge S a p X ∧ charge S a p X ≤ 5*weight p X := by
  rw [charge]
  split
  · rename_i h
    obtain ⟨i,k,rfl⟩ := List.length_eq_two.mp h
    simp only [weight_cons,weight_nil,adjust]
    have := rebate_bounds S a (p i)
    have := rebate_bounds S a (p k)
    omega
  omega

theorem two (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (j : I) (e : 0 < l) (v : i ≠ k) :
    charge S (a+l) (stretch p j l) [i,k] + marks S a (p j) l ≤
      charge S a p [i,k] := by
  have u := rises S a (p j) e
  have d := mark_limit S a (p j) e
  by_cases f : j = i
  · subst i
    simp only [charge,List.length_cons,List.length_nil,ite_true,weight_cons,
      weight_nil,adjust,stretch,v,ite_false,stays]
    omega
  by_cases g : j = k
  · subst k
    simp only [charge,List.length_cons,List.length_nil,ite_true,weight_cons,
      weight_nil,adjust,stretch,f,ite_false,stays]
    omega
  simp only [charge,List.length_cons,List.length_nil,ite_true,weight_cons,
    weight_nil,adjust,stretch,f,g,ite_false,stays]
  omega

theorem stretch_cost (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (j : I) (e : 0 < l) (d : X.Nodup)
    (g : Even X.length) (b : X ≠ []) :
    charge S (a+l) (stretch p j l) X + marks S a (p j) l ≤ 5*weight p X := by
  by_cases v : X.length = 2
  · obtain ⟨i,k,rfl⟩ := List.length_eq_two.mp v
    exact (two S a p j e (by simpa using d)).trans (charge_bounds ..).2
  have z := Nat.even_iff.mp g
  have h : 4 ≤ X.length := by have := List.length_pos_iff.mpr b;omega
  have f := mark_limit S a (p j) e
  rw [charge,ite_eq_right v,stretch_weight _ _ _ d]
  have m : 4*l ≤ (X.length:ℤ)*l := mul_le_mul_of_nonneg_right (by omega) e.le
  split <;> omega

inductive Bound (S : Finset ℤ) (a : ℤ) (p : I → ℤ) (w : ℤ) : D → Prop
  | zero : Bound S a p w 0
  | add {x y : D} : Bound S a p w x → Bound S a p w y → Bound S a p w (x+y)
  | scale {x : D} (c : F) : Bound S a p w x → Bound S a p w (c • x)
  | term' (X : List I) : X.Nodup → Even X.length → charge S a p X ≤ w →
      Bound S a p w (term F X)

theorem Bound.grow (f : Bound S a p w x) (h : w ≤ d) : Bound S a p d x := by
  induction f with
  | zero => exact .zero
  | add _ _ g h => exact g.add h
  | scale c _ g => exact g.scale c
  | term' X n e b => exact .term' X n e (b.trans h)

theorem Bound.single (g : Bound S a p w x) : Space none p (w + 4*S.card) x := by
  induction g with
  | zero => exact .zero
  | add _ _ g h => exact g.add h
  | scale c _ g => exact g.scale c
  | term' X _ e b =>
    have := (charge_bounds S a p X).1
    exact (Space.init F none p X e).grow (by omega)

theorem Bound.clean (g : Bound S a p w x) : Bound S a p w (wipe x) := by
  induction g with
  | zero => rw [map_zero]; exact .zero
  | add _ _ g h => rw [map_add]; exact g.add h
  | scale c _ g => rw [map_smul]; exact g.scale c
  | term' X n e b =>
    cases X with
    | nil => change Bound _ _ _ _ (wipe 1); rw [wipe_one]; exact .zero
    | cons => rw [wipe_word]; exact .term' _ n e b

theorem initial (g : Exposure p s w b x y) (o : ∀ i, s i % 2 = 1)
    (e : b % 2 = 0) (a : ℤ) (S : Finset ℤ) :
    Bound S a p (5*w) x := by
  have f := g.polys
  clear g
  induction f with
  | zero => exact .zero
  | add _ _ g h => exact g.add h
  | scale c _ g => exact g.scale c
  | leaf X n f t =>
    exact .term' _ n (even_count o (X:=X) (by rwa [t])) ((charge_bounds ..).2.trans (by omega))

end NR15.Flag.RT
