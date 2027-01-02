import NR15.Flag.RTCharge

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

theorem push_pair (f : Allowed p s j v) (i k : I) (S : Finset ℤ) (a : ℤ) :
    Bound S a p (charge S a p [i,k]) (push (rebase j v) (term F [i,k])) := by
  have pair (u t : I) :
      Bound S a p (charge S a p [u,t]) (gen F (axis F u) * gen F (axis F t)) := by
    have g : gen F (axis F u) * gen F (axis F t) = term F [u,t] := by simp [term,word]
    rw [g]
    by_cases h : u = t
    · rw [repeat_zero F (by simp [h])]
      exact .zero
    exact .term' _ (by simp [h]) ⟨1,rfl⟩ le_rfl
  simp only [term,word,map_mul,mul_one,push_gen,rebase_axis,map_add,map_smul,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  refine .add (.add (pair _ _) ?_) ?_
  · by_cases e : offset j v i = 0
    · rw [e,zero_smul]; exact .zero
    have z := rebate_mono S a (f.coeff i e).1
    apply Bound.scale
    apply (pair _ _).grow
    simp only [charge,List.length_cons,List.length_nil,ite_true,weight_cons,weight_nil,adjust]
    omega
  rw [show gen F (axis F j) * gen F (axis F j) = 0 by
    simpa [term,word] using repeat_zero F (X:=[j,j]) (by simp),smul_zero,add_zero]
  by_cases e : offset j v k = 0
  · rw [e,zero_smul]; exact .zero
  have z := rebate_mono S a (f.coeff k e).1
  apply Bound.scale
  apply (pair _ _).grow
  simp only [charge,List.length_cons,List.length_nil,ite_true,weight_cons,weight_nil,adjust]
  omega


theorem Bound.advance (f : Bound S a p w x) (e : 0 < l) (j : I) :
    Bound S (a+l) (stretch p j l) (w - marks S a (p j) l) (wipe x) := by
  induction f with
  | zero => rw [map_zero]; exact .zero
  | add _ _ g h => rw [map_add]; exact g.add h
  | scale c _ g => rw [map_smul]; exact g.scale c
  | term' X n m b =>
    cases X with
    | nil => change Bound _ _ _ _ (wipe 1); rw [wipe_one]; exact .zero
    | cons i X =>
      rw [wipe_word]
      apply Bound.term' _ n m
      refine le_sub_iff_add_le.mpr (le_trans ?_ b)
      by_cases v : (i::X).length = 2
      · obtain ⟨i,k,h₁⟩ := List.length_eq_two.mp v
        rw [h₁] at n ⊢
        exact two S a p j e (by simpa using n)
      conv_rhs => rw [charge,ite_eq_right v]
      exact stretch_cost S a p j e n m (by simp)

theorem Bound.move (f : Bound S a p w x) (g : Legal p s A) (r : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (e : 0 < l) (b : v j = 1) :
    Bound S (a+l) (stretch p j l) (w - marks S a (p j) l) (wipe (liftAt A j v b x)) := by
  induction f with
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ g h => rw [map_add,map_add]; exact g.add h
  | scale c _ g => rw [map_smul,map_smul]; exact g.scale c
  | term' X n m d =>
    apply Bound.grow (w:=charge S a p X - marks S a (p j) l) _ (by omega)
    by_cases z : X.length = 2
    · obtain ⟨i,k,rfl⟩ := List.length_eq_two.mp z
      rw [drop_pair]
      exact (push_pair r i k S a).advance e j
    rw [charge,ite_eq_right z]
    obtain ⟨_,v⟩ := lift_filter g r b (Exposure.of_term (F:=F) p s X)
    exact (initial v o (mod_two s o X m) a S).advance e j

theorem Bound.step (f : Bound S a p w (wipe x)) (g : Legal p s A) (r : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (e : 0 < l) (b : v j = 1) :
    Bound S (a+l) (stretch p j l) (w - marks S a (p j) l) (wipe (liftAt A j v b x)) := by
  have z : liftAt A j v b 1 = 1 := by
    change Spin.single j v A 1 = 1
    rw [Spin.single,A.one,map_one]
  have y := f.move g r o e b
  rw [wipe_eq x,map_sub,map_smul,z] at y
  rwa [map_sub,map_smul,wipe_one,smul_zero,sub_zero] at y

end NR15.Flag.RT
