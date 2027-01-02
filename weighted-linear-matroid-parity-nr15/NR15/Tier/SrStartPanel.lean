import NR15.Tier.SrLand

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
   {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect
namespace Dual
variable {v v' : View F} {J : Matrix (Fin n) (Fin n) F}
variable {s : View F}
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}
open NR53.Phys.Reader.Collect.ByOwner

variable {owner : Mem ℕ} {tag : Fin n → Y} {w : Mem F}
  {η : Fin n → F}

def Owns (owner : Mem ℕ) (tag : Fin n → Y) :=
  ∀ i j : Fin n, owner i.val = owner j.val ↔ tag i = tag j

def Rows (a : ℕ) (K : Matrix (Fin n) (Fin n) F) (f : Grid F) :=
  ∀ i j : Fin n, i.val < a → f (i.val+1) (j.val+1) = K i j

def window (n a : ℕ) (v : Grid F) (x : Mem F) : Grid F :=
  rectangle (a+1) (n+1) fun i j => if i = 0 then x (j-1) else v i j

def lit (owner : Mem ℕ) (f : Grid F) (x t : Mem F) (i j : ℕ) :=
  (if owner i = owner j then f (i+1) (j+1) else 0) - (x i*t j - t i*x j)

def table (n a : ℕ) (owner : Mem ℕ) (f : Grid F) (x t : Mem F) : Grid F :=
  rectangle (a+1) (n+1) fun i j =>
    if i = 0 then x (j-1) else lit owner f x t (i-1) (j-1)

theorem window_depicts (p : Rows a K f) (r : Copied u x) :
    Depicts a K x (window n a f u) := by
  constructor
  · intro i
    rw [window,rectangle_in _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ i.isLt),
      ite_eq_left rfl,Nat.succ_sub_one,r]
  intro i j y
  rw [window,rectangle_in _ (Nat.succ_lt_succ y) (Nat.succ_lt_succ j.isLt),
    ite_eq_right (Nat.succ_ne_zero _),p i j y]

theorem table_depicts (p : Rows a (transport G K) f)
    (g : Internal tag G) (h : Owns owner tag)
    (y : Copied u (G *ᵥ x)) (z : Copied w (G *ᵥ η)) :
    Depicts a (transport G (onChildren tag K - biv x η)) (G *ᵥ x)
      (table n a owner f u w) := by
  constructor
  · intro i
    rw [table,rectangle_in _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ i.isLt),
      ite_eq_left rfl,Nat.succ_sub_one,y]
  intro i j b
  have : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  rw [table,rectangle_in _ (Nat.succ_lt_succ b) (Nat.succ_lt_succ j.isLt),
    ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,Nat.succ_sub_one,lit,
    p i j b,y,y,z,z,transport_sub,transport_biv,Retie.same_group g,Matrix.sub_apply]
  by_cases l : tag i = tag j
  · rw [ite_eq_left ((h i j).mpr l),onChildren_same l]
    rfl
  rw [ite_eq_right (mt (h i j).mp l),onChildren_diff l]
  rfl

end Dual
end NR15.Small.Screen

