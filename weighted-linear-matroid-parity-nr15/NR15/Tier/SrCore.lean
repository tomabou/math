import NR15.Tier.SrCanvas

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


def Stable (n a : ℕ) (v : Mem (Pile F)) :=
  tab (blankPile F) n (fun i => canon (Archive.empty F n a) (v i)) = v

theorem cap_stable (n a : ℕ) (z : Cabinet F) : Stable n a (cap n a z) := by
  unfold Stable cap
  funext i
  by_cases h : i < n
  · rw [tab_in _ _ h,tab_in _ _ h]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases e : j < (z.2 i).2.1
    · simp only [canon,tab_in _ _ e,fill]
    simp only [canon,tab_out _ _ (le_of_not_gt e)]
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

theorem cap_thin (n a : ℕ) (z : Cabinet F) : cap n a (thin z) = cap n a z := rfl

structure Core (τ : Reprice.Task X n) (a : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (b : Canvas F) : Prop where
  shape : b.1 = (n,a)
  pin : b.heads = (emptyPage n a (stamp τ) (padAxes π 0) κ).heads
  stored : b.cache = (emptyPage n a (stamp τ) (padAxes π 0) κ).towers
  stable : Stable n a b.cache
  price : b.prices = padAxes p 0

theorem padded (h : evalAt n (emptyPage n a labels fees κ).fees = p) :
    (emptyPage n a labels fees κ).fees = padAxes p 0 := by
  let y := emptyPage n a labels fees κ
  have d : y.width = n := rfl
  change y.fees = _
  rw [← h,Refill.File.fees,d,Observed.pad_tab]
  apply congrArg (fun p : Fin n → ℤ => padAxes p 0)
  funext i
  change _ = y.fees i.val
  rw [Refill.File.fees,d,tab_in _ _ i.isLt]

theorem Core.load (e : Core τ a κ π p b₀)
    (j : thin z = localInput (emptyPage n a (stamp τ) (padAxes π 0) κ) (padAxes x 0) α budget)
    (c : evalAt n z.1.1.1.2 = p) (v : Copied u x) : b₀.load u α budget = thin z := by
  change evalAt n (thin z).1.1.1.2 = p at c
  rw [j] at c
  have y : p = evalAt n (emptyPage n a (stamp τ) (padAxes π 0) κ).fees := c.symm
  have w : b₀.width = n := congrArg Prod.fst e.shape
  rw [Canvas.load,w,e.shape,e.pin,e.price,e.stored,Observed.pad_tab,
    show (fun i : Fin n => u i.val) = x from funext v,← padded y.symm,j]
  rfl

theorem Core.cap_eq (e : Core τ a κ π p b₀) (v : b₀.cache = (thin z).2) :
    cap n a z = b₀.cache := by
  rw [← cap_thin,cap,← v]
  exact e.stable

end Dual
end NR15.Small.Screen

