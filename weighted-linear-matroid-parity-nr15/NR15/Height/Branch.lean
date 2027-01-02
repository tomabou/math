import NR15.Height.Filter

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

theorem adjusted_allowed (g : Allowed p s j v) (θ : Option ℤ) :
    Allowed (adjusted θ p) s j v := fun i e => ⟨mono θ (g i e).1,(g i e).2⟩

theorem drop_pair (A : Form F (I → F)) (r : v j = 1) (i k : I) :
    wipe (liftAt A j v r (term F [i,k])) =
    wipe (push (rebase j v) (term F [i,k])) := by
  change wipe (push (rebase j v) (A.C (term F [i,k]))) = _
  simp only [term,word,mul_one,A.two,map_add,Algebra.algebraMap_eq_smul_one,map_smul,map_one,wipe_one,smul_zero,add_zero]

theorem pair_bound (A : Form F (I → F)) (a : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (h : 0 < l) (r : v j = 1) (θ : Option ℤ) (i k : I) :
    Space (lower θ l) (stretch p j l) (bill θ p [i,k] - meet θ (p j) l)
      (wipe (liftAt A j v r (term F [i,k]))) := by
  rw [drop_pair]
  have u := (Exposure.of_term (F:=F) (adjusted θ p) s [i,k]).rebase_at
    (adjusted_allowed a θ) (g:=atPrice (adjusted θ p) j v) (fun _ => rfl)
  rw [show bill θ p [i,k] = weight (adjusted θ p) [i,k] by
    rw [adjust_sum,bill,saving,ite_eq_left (by rfl)]]
  exact of_polys u.polys o (mod_two _ o _ (by exact ⟨1,rfl⟩)) h j

theorem mono_bound (d : Legal p s A) (a : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (h : 0 < l) (r : v j = 1) (θ : Option ℤ)
    (X : List I) (b : Even X.length) :
    Space (lower θ l) (stretch p j l) (bill θ p X - meet θ (p j) l)
      (wipe (liftAt A j v r (term F X))) := by
  by_cases e : X.length = 2
  · obtain ⟨i,k,rfl⟩ := List.length_eq_two.mp e
    exact pair_bound A a o h r θ _ _
  rw [bill,saving,ite_eq_right e,sub_zero]
  obtain ⟨_,u⟩ := lift_filter d a r (Exposure.of_term (F:=F) p s X)
  exact of_polys (adjust_polys u.polys θ).choose_spec o (mod_two _ o _ b) h j

theorem Space.move (f : Space θ p w x) (d : Legal p s A) (a : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (h : 0 < l) (r : v j = 1) :
    Space (lower θ l) (stretch p j l) (w - meet θ (p j) l)
      (wipe (liftAt A j v r x)) := by
  induction f with
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ c e => rw [map_add,map_add]; exact c.add e
  | scale r _ c => rw [map_smul,map_smul]; exact c.scale r
  | term' X _ b u => exact (mono_bound d a o h r θ X b).grow (by omega)


end NR15.Height
