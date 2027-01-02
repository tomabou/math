import NR15.Tier.WaPoint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}



def zoneRows (α : Spin.Structure I) : Finset I := univ.filter (· ∈ α.zone)

def balance (α : Spin.Structure I) : ℤ :=
  match α with
  | .void => 0
  | .pair _ _ => 0
  | .merge α β => balance α + balance β
  | .stretchBy l α => balance α + 2*l - (zoneRows α).card * l

theorem in_zoneRows (α : Spin.Structure I) (a : I) : a ∈ zoneRows α ↔ a ∈ α.zone := by
  simp [zoneRows]

theorem charge_shift (s : I → ℤ) (l : ℤ) (m : a ∈ α.zone) :
    ∑ i ∈ zoneRows α, stretch s a l i = (∑ i ∈ zoneRows α, s i) + 2*l - (zoneRows α).card * l := by
  have g (i : I) : stretch s a l i = s i + (if a = i then 2*l else 0) - l := by
    unfold stretch
    split <;> omega
  simp only [g, sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul, sum_ite_eq,
    ite_eq_left ((in_zoneRows α a).mpr m)]

theorem charged {chk : Check F I} {o : ℕ}
    (h : Taped chk r₀ o α π s t P₀ B) :
    (∑ i ∈ zoneRows α, s i) = (∑ i ∈ zoneRows α, π i) + balance α := by
  induction h with
  | void => simp [balance, zoneRows, Spin.Structure.zone]
  | pair _ q _ =>
    rw [balance,add_zero]
    exact sum_congr rfl (fun i c => (q i ((in_zoneRows _ _).mp c)).symm)
  | @merge o α β π p σ T₀ T₁ A B _ _ d h k =>
    have f : zoneRows (.merge α β) = zoneRows α ∪ zoneRows β := by
      ext i
      simp only [in_zoneRows,mem_union,Spin.Structure.zone,Set.mem_union]
    have z : Disjoint (zoneRows α) (zoneRows β) :=
      Finset.disjoint_left.mpr (fun i m n => Set.disjoint_left.mp d
        ((in_zoneRows _ _).mp m) ((in_zoneRows _ _).mp n))
    rw [f,sum_union z,sum_union z,h,k,balance]
    omega
  | @raise o α π p σ T A l a _ _ _ _ _ held _ _ _ _ _ _ _ ih =>
    rw [show zoneRows (.stretchBy l α) = zoneRows α from rfl,charge_shift p l held,ih,balance]
    omega
  | @adjust o α π s t π' s' t' T A _ _ e ih =>
    have g : (∑ i ∈ zoneRows α, π i) = (∑ i ∈ zoneRows α, π' i) :=
      sum_congr rfl (fun i c => (e i ((in_zoneRows _ _).mp c)).1)
    have f : (∑ i ∈ zoneRows α, s i) = (∑ i ∈ zoneRows α, s' i) :=
      sum_congr rfl (fun i c => (e i ((in_zoneRows _ _).mp c)).2.1)
    rwa [← g,← f]

end NR15.Radius
