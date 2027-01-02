import NR15.Height.Combine
import NR53.SwapRule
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

open scoped Classical

theorem cut_word (L : Set I) (F : Type) [Field F] (X : List I) :
    push (mask F L) (term F X) = if (∀ i ∈ X, i ∈ L) then term F X else 0 := by
  induction X with
  | nil => simp [term,word]
  | cons i X ih =>
    change push (mask F L) (_ * term F X) = _
    rw [map_mul,ih,push_gen,mask_axis]; simp only [List.forall_mem_cons]
    by_cases b : i ∈ L
    · rw [ite_eq_left b]
      by_cases e : ∀ i ∈ X, i ∈ L
      · rw [ite_eq_left e,ite_eq_left ⟨b,e⟩]; rfl
      · rw [ite_eq_right e,ite_eq_right (fun g => e g.2),mul_zero]
    · simp only [b,false_and,ite_false,map_zero,zero_mul]

theorem reassign (a : Space θ p w x) (u : ∀ i ∈ L, p i = q i) :
    Space θ q w (push (mask F L) x) := by
  induction a with
  | zero => rw [map_zero]; exact .zero
  | add _ _ c d => rw [map_add]; exact c.add d
  | scale r _ c => rw [map_smul]; exact c.scale r
  | term' X n e b =>
    rw [cut_word]
    split
    · rename_i r
      apply Space.term' X n e
      unfold bill saving at *
      rwa [Rule.reweight X p q (fun i h => u i (r i h)),
        Rule.reweight X (fun i => level θ (p i)) (fun i => level θ (q i))
          (fun i h => congrArg (level θ) (u i (r i h)))] at b
    · exact .zero

theorem Space.region (a : Space θ p w x) (h : OnAxes L x) (u : ∀ i ∈ L, p i = q i) :
    Space θ q w x := by simpa only [h.masked] using reassign a u

theorem Space.init (F : Type) [Field F] (θ : Option ℤ) (p : I → ℤ) (X : List I)
    (e : Even X.length) : Space θ p (5*weight p X) (term F X) :=
  Space.word' F e (sub_le_self _ (saving_bound ..).1)


end NR15.Height
