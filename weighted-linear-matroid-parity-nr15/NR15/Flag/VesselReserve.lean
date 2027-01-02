import NR15.Flag.VesselCargo
import NR15.Flag.VesselAtlas
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {E : Pullback F N}
    {Y₀ Y₁ : Fin N → Fin N → F} {P Q U : Mix.Reg F N}
    {M₀ : Mix.Shelf} {G : Grid F}
    {seed : Chamber.Cell F N m}

def fieldRows (s : Fin N → ℤ) (ξ : Mem ℕ) (Y : Fin N → Fin N → F) :=
  Foam.lines s ξ univ Y

def safePart (p : Level.Sound N x) (q : Fold.Slot x)
    (s : Fin N → ℤ) (ξ : Mem ℕ) (Y : Fin N → Fin N → F) (U : Mix.Reg F N) :=
  U ⊔ Foam.lines s ξ (univ \ Fold.Body p q) Y

def rebase (p : Level.Sound N x) (q : Fold.Slot x)
    (Y Z : Fin N → Fin N → F) :=
  fun i => if i ∈ Fold.Body p q then Z i else Y i

structure Reserve (p : Level.Sound N x) (q : Fold.Slot x)
    (s : Fin N → ℤ) (ξ : Mem ℕ) (K R S : ℕ) (t : Fold.Slot x → ℕ)
    (Y : Fin N → Fin N → F) (U P : Mix.Reg F N) (M : Mix.Shelf) : Prop where
  old : P = U ⊔ fieldRows s ξ Y
  valid : Mix.consistent P
  index : Mix.Indexed M P
  room : ∀ c, (Mix.get M c).1 + 2*Cloth.width K R c ≤ S*Cloth.width K R c
  immutable : ∀ c j v, U c j v → ∀ i : Fin N, ξ i.val ≠ j
  private_slot : ∀ c j v, U c j v → j ∉ keepers K p t q
  legal : ∀ i : Fin N, ξ i.val = Zone.physical K i.val
  dims : N ≤ K

variable (res : Reserve p q s ξ K R S t₀ Y₀ U P M₀)
    {g : Bundle.Packet} (owned : Crossing.support g false ⊆ keepers K p t₀ q)

include res
theorem Reserve.apart (i : Fin N) : ξ i.val ∉ keepers K p t₀ q := by
  rw [res.legal i]
  exact fun e => Zone.physical_safe (i.isLt.trans_le res.dims) (keeper e)

theorem Reserve.inj : Function.Injective (fun i : Fin N => ξ i.val) := by
  intro i j h
  change ξ i.val = ξ j.val at h
  rw [res.legal i,res.legal j] at h
  exact Fin.ext (Nat.add_left_cancel h)

theorem Reserve.permanent : U ≤ P := by rw [res.old];exact le_sup_left

theorem Reserve.no_slot {c i v} (w : P c i v) : i ∉ keepers K p t₀ q := by
  rw [res.old] at w
  rcases w with w|⟨j,_,rfl,_⟩
  · exact res.private_slot _ _ _ w
  exact res.apart _

include owned in
theorem Reserve.free : Mix.Away P (Mix.armShelf g) := by
  intro c i v h d w
  exact res.no_slot h (owned (Mix.all_wanted ((Mix.armShelf_mem g).mp w)))

theorem Reserve.intact : safePart p q s ξ Y₀ U ≤ P := by
  rw [res.old]
  exact sup_le_sup le_rfl (by
    rintro c i v ⟨j,_,rfl,h,rfl⟩
    exact ⟨j,mem_univ _,rfl,h,rfl⟩)

theorem Reserve.unchanged (Y : Fin N → Fin N → F) :
    Mix.Records M₀ (U ⊔ fieldRows s ξ Y) := by
  intro c i
  rw [res.index.records c i,res.old]
  constructor
  · rintro ⟨v,h|⟨j,_,rfl,w,rfl⟩⟩
    · exact ⟨v,.inl h⟩
    exact ⟨_,.inr ⟨j,mem_univ _,rfl,w,rfl⟩⟩
  rintro ⟨v,h|⟨j,_,rfl,w,rfl⟩⟩
  · exact ⟨v,.inl h⟩
  exact ⟨_,.inr ⟨j,mem_univ _,rfl,w,rfl⟩⟩

theorem Reserve.fixed_rows (Y : Fin N → Fin N → F) :
    Mix.consistent (U ⊔ fieldRows s ξ Y) := by
  rintro c d i u v (g|⟨k,_,hk,_,rfl⟩) (h|⟨l,_,hl,_,rfl⟩)
  · exact res.valid _ _ _ _ _ (res.permanent _ _ _ g) (res.permanent _ _ _ h)
  · exact (res.immutable _ _ _ g l hl).elim
  · exact (res.immutable _ _ _ h k hk).elim
  exact congrArg Y (res.inj (hk.trans hl.symm))

end NR15.Flag.Aux.Vessel
