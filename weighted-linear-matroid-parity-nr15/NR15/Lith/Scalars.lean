import NR15.Lith.Contact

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
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

theorem bare (m : X.Nodup) (k : ∀ i ∈ X, i ∉ L) (h : OnAxes L x) :
    toggle F X x = term F X * x := by
  induction X with
  | nil => exact (one_mul _).symm
  | cons i t ih =>
    rw [List.nodup_cons] at m
    have a : OnAxes {j | j ≠ i} (term F t) :=
      term_in (fun j n e => m.1 (e ▸ n))
    have b : OnAxes {j | j ≠ i} x :=
      h.more (fun j n e => k i List.mem_cons_self (e ▸ n))
    rw [toggle_cons,ih m.2 (fun j g => k _ (List.mem_cons_of_mem i g)),flip_apply,
      cut_miss (a.product b) (show i ∉ {j | j ≠ i} from fun e => e rfl),add_zero,
      show term F (i::t) = gen F (axis F i) * term F t from rfl,mul_assoc]

def run (A : Form F (I → F)) (X : List I) : D →ₗ[F] F :=
  vac.toLinearMap.comp (A.C.comp (LinearMap.mulLeft F (term F X.reverse)))

theorem per (A : Form F (I → F)) (X : List I) (x : D) :
    run A X x = vac (A.C (term F X.reverse * x)) := rfl

theorem idle (A : Form F (I → F)) (x : D) : run A [] x = vac (A.C x) := by
  rw [per,show term F ([] : List I).reverse = 1 from rfl,one_mul]

theorem expressed {K : Form F (I → F)} {c₀ : F} (m : X.Nodup)
    (r : ∀ z, vac (A.C ((toggle F X).symm z)) = vac (K.C z) * c₀)
    (q : ∀ i ∈ X, i ∉ L) (h : OnAxes L x) :
    run A X x = c₀ * run K [] x := by
  have u := r x
  rw [Spin.inverse,bare (List.nodup_reverse.mpr m) (fun i e => q i (List.mem_reverse.mp e)) h,
    mul_comm] at u
  rw [per,idle,u]


end NR15.Lith
