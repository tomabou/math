import NR15.Height.Space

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

theorem repeat_zero (F : Type) [Field F] (a : ¬ X.Nodup) : term F X = 0 := by
  induction X with
  | nil => exact (a List.nodup_nil).elim
  | cons i X ih =>
    by_cases e : i ∈ X
    · exact word_kill _ e
    · change _ * term F X = 0
      rw [ih (fun b => a (List.nodup_cons.mpr ⟨e,b⟩)),mul_zero]

theorem Space.word' (F : Type) [Field F] (e : Even X.length) (b : bill θ p X ≤ w) :
    Space θ p w (term F X) := by
  by_cases d : X.Nodup
  · exact .term' X d e b
  rw [repeat_zero F d]
  exact .zero

theorem Space.prefixed (a : Space θ p w y) (e : Even X.length) :
    Space θ p (w+5*weight p X+4) (term F X * y) := by
  induction a with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ a b => rw [mul_add]; exact a.add b
  | scale c _ a => rw [mul_smul_comm]; exact a.scale c
  | term' Y _ g d =>
    rw [← word_append]
    apply Space.word' F (by rw [List.length_append]; exact e.add g)
    have := saving_bound θ p Y
    have := saving_bound θ p (X++Y)
    unfold bill at *
    have r : weight p (X++Y) = weight p X + weight p Y := by simp [weight]
    omega

theorem Space.combine (a : Space θ p w x) (b : Space θ p u y) :
    Space θ p (w+u+8) (x*y) := by
  induction a with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ a c => rw [add_mul]; exact a.add c
  | scale c _ a => rw [smul_mul_assoc]; exact a.scale c
  | term' X _ e t =>
    apply (b.prefixed e).grow
    unfold bill at t
    have := saving_bound θ p X
    omega

theorem Space.final (a : Space θ p w x) (r : Legal p s A)
    (h : vac (A.C x) ≠ 0) : 0 ≤ w + 4 := by
  induction a with
  | zero => simp at h
  | @add x _ _ _ a b =>
    rw [map_add,map_add] at h
    by_cases e : vac (A.C x) = 0
    · apply b; simpa [e] using h
    · exact a e
  | scale c _ a => apply a; intro g; simp [g] at h
  | term' X _ _ b =>
    have m := ((Exposure.of_term (F:=F) p s X).contract r.zero_slack).scalar.1 h
    unfold bill at b
    have := saving_bound θ p X
    omega


end NR15.Height
