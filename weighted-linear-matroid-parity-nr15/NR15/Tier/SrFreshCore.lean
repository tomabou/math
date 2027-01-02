import NR15.Tier.SrBeginPoint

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
variable {b₀ : Canvas F} {d₀ : Header}

variable {probe' : ℕ → Fin n → F}

def blank (F : Type) [Field F] := fun _ : ℕ => blankPile F

theorem fresh_cap (n a : ℕ) : Stable n a (blank F) := by
  funext i
  by_cases b : i < n
  · rw [tab_in _ _ b]
    exact canon_flat _ ⟨Iff.rfl,by intro i h; exact False.elim (Nat.not_lt_zero _ h)⟩ rfl
  rw [tab_out _ _ (le_of_not_gt b)]
  rfl

theorem fresh_towers (n a : ℕ) (l : Mem ℕ) (f : Mem ℤ) :
    (emptyPage n a l f (firstTape F n)).towers = blank F := by
  let y := emptyPage n a l f (firstTape F n)
  have d : y.width = n := rfl
  funext i
  change y.towers i = _
  rw [Refill.File.towers,d]
  by_cases e : i < n
  · rw [tab_in _ _ e,Refill.File.line,d,tab_in _ _ e]
    rfl
  rw [tab_out _ _ (le_of_not_gt e)]
  rfl

theorem fresh_heads (τ : Reprice.Task X n) (a : ℕ) (f : Mem ℤ) :
    (emptyPage n a (stamp τ) f (firstTape F n)).heads = stamp τ := by
  let y := emptyPage n a (stamp τ) f (firstTape F n)
  have d : y.width = n := rfl
  funext i
  change y.heads i = _
  rw [Refill.File.heads,d]
  by_cases e : i < n
  · rw [tab_in _ _ e,Refill.File.line,d,tab_in _ _ e]
    rfl
  rw [tab_out _ _ (le_of_not_gt e),stamp,padAxes,dite_eq_right e]

theorem origin_pin (τ : Reprice.Task X n) (a : ℕ) (π : Fin n → ℤ) :
    currentPin n (zeroInput τ a (firstTape F n) π) = Recording.label τ := by
  funext i
  have e : (zeroInput τ a (firstTape F n) π).1.1.1.1.2.1 i.val =
      (Recording.label τ i).val := (congrFun (fresh_heads (F:=F) τ a (padAxes π 0)) i.val).trans
        (pad_axis _ _ i)
  simp [currentPin,e]

theorem fresh_order (τ : Reprice.Task X n) (a : ℕ) (π : Fin n → ℤ) :
    Scale n a 0 (zeroInput τ a (firstTape F n) π) := by
  let z := zeroInput τ a (firstTape F n) π
  have h : z.2 = blank F := fresh_towers _ _ _ _
  have g (i : Fin n) : (piles n z i).2.1 = 0 := by
    change (z.2 i.val).2.1 = _
    rw [h];rfl
  refine ⟨rfl,rfl,?_,?_,fun i => (g i).trans_le (Nat.zero_le _)⟩
  · intro i
    rw [origin_pin]
    refine Bands.Tree.flat ?_ ?_ (fun i _ => g i)
    · simp [Recording.label]
    intro _
    refine ⟨τ.fst (τ.name i),τ.snd (τ.name i),?_⟩
    intro j v
    change Recording.label τ j = Recording.label τ i at v
    apply τ.pairs
    simpa [Recording.label] using congrArg τ.name v
  rw [Nat.zero_mul]
  exact le_of_eq (sum_eq_zero fun i _ => Pile.no_run (g i))

end Dual
end NR15.Small.Screen

