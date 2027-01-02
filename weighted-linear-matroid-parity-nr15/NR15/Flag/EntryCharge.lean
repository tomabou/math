import NR15.Flag.EntryBill

/-! One concrete bound for the entire slot. Its dependence on
side sizes is affine and independent of the stored chain length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k (limit r.sound) l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    {B : Bundle.Block F}

variable {I : Ids} {P₀ : Bundle.Packet}
    (hit : Delivered b₀ a y s n U₀ Z ξ γ ψ B d P₀)
    {Y₀ : Grid F}
open Pale

variable (a₀ : Layout r.sound a I)
    (record : Delivered r.sound a y s n U₀ Z ξ γ ψ B d P₀)
    (pre : prePale r.sound a n ξ γ ψ M I Y₀)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
local notation "X₁" => paleArray (M,a.val,I) N n B Y₀
local notation "V₁" => Slip.plan (X₁)


def tailCost (δ : ℝ) (N R k : ℕ) :=
  ((N + 2*k + k*(R+1):ℕ):ℝ) + Script.bill δ (dark_limit N R) 1 1 (3*k)

def slotCost (δ : ℝ) (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  ((2*N + price b₀ a:ℕ):ℝ) + tailCost δ N (Level.count x) #(Fold.Light b₀ a)

variable {δ : ℝ} (positive : 0 < δ)
    {D₀ : Ledger F N (Fin m)} {θ₁ : D₀.Slot → Fin N}
    (v₀ : Solved r.sound a y s n U₀ Z ξ γ ψ (finalSlot (M,a.val,I) n B Y₀) D₀ P₀ θ₁)

include positive in
theorem tail_lower {R k : ℕ} : ((N + 2*k + k*(R+1):ℕ):ℝ) ≤ tailCost δ N R k :=
  le_add_of_nonneg_right ((Script.billed positive).trans' (by positivity))

include r in
theorem totalBody : (Fold.body (lists (M,a.val))).1 ≤ N := by
  rw [show (Fold.body (lists (M,a.val))).1 =
    #((Fold.Body r.sound a).image Fin.val) from (r.more a).body.2]
  exact card_image_le.trans (by simpa using card_le_univ (Fold.Body r.sound a))

local notation "S₁" => ((G₁) : Deck.Dock F)
local notation "Q₁" => (((((M,a.val),n,U₀),Y,Z),I,Y₀) : Demand F)
local notation "H₁" => tailJob (Q₁) B

include positive r light record v₀ a₀ in
theorem tail_bound :
    Payment δ (H₁) (dark_limit N (Level.count x)) (slotCost δ r.sound a) := by
  let k := #(Fold.Light r.sound a)
  let R := Level.count x
  have h : I.1 ≤ k := pale_count a₀
  have g : ((N+2*k+k*(R+1):ℕ):ℝ) ≤ slotCost δ r.sound a :=
    (tail_lower positive).trans (le_add_of_nonneg_left (by positivity))
  have x₀ : (N:ℝ) ≤ slotCost δ r.sound a :=
    (Nat.cast_le.mpr (by omega : N ≤ N+2*k+k*(R+1))).trans g
  refine ⟨record.short light,?_,?_,(Nat.cast_le.mpr (totalBody (a:=a) r)).trans x₀,?_⟩
  · change Script.bill _ _ _ _ (3*I.1) ≤ _
    have p : 0 ≤ Script.fee δ (dark_limit N R) 1 :=
      le_trans zero_le_one (Script.amount positive)
    refine le_trans (b:=Script.bill δ (dark_limit N R) 1 1 (3*k)) ?_ ?_
    · unfold Script.bill
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (add_le_add_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h)) _) _) (by positivity)
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · have s : settle (H₁) = V₁ := by
      change Slip.plan (paleArray _ (Level.width (Fold.Panel.cabinet M)) _ _ _) = _
      rw [room_eq r]
      rfl
    rw [s]
    have u := Slip.usage r (X:=(X₁)) rfl record.seen.toStores a₀ record.cell light.white
    exact (Nat.cast_le.mpr (u.trans (Nat.add_le_add
      (Nat.add_le_add (full_count _ _) (Nat.mul_le_mul_left _ h))
      (Nat.mul_le_mul h (Nat.succ_le_succ (card_black _ _)))))).trans g
  have z := v₀.size.trans_le (by simpa using card_le_univ (Fold.Body r.sound a) :
    #(Fold.Body r.sound a) ≤ N)
  exact (Nat.cast_le.mpr (v₀.frame.stores.len.trans_le
    ((Nat.le_succ _).trans z))).trans x₀

end Bottom
end NR15.Flag.Ordered
