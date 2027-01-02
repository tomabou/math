import NR15.Flag.VesselReserve
import NR15.Flag.RampPocket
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

variable (res : Reserve p q s ξ K R S t₀ Y₀ U P M₀)
    {g : Bundle.Packet} (owned : Crossing.support seed.packet false ⊆ keepers K p t₀ q)
    {M₁ : Mix.Shelf}
    {c : Bool}
local notation "arms₀" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "add₀" => (Mix.union M₀ arms₀)
local notation "next₀" => (rebase p q Y₀ (Chamber.Cell.row seed E))
local notation "keep₀" => (safePart p q s ξ Y₀ U)
local notation "give₀" => (Foam.lines s ξ (Fold.Body p q) (Chamber.Cell.row seed E) ⊔ cargo E seed)
local notation "last₀" => (cargo E seed)
local notation "fwd₀" => (U ⊔ last₀)
local notation "post₀" => (fwd₀ ⊔ fieldRows s ξ next₀)

theorem refreshed : post₀ ≤ keep₀ ⊔ give₀ := by
  rintro c i v ((u|u)|⟨j,m,rfl,w,rfl⟩)
  · exact .inl (.inl u)
  · exact .inr (.inr u)
  by_cases t : j ∈ Fold.Body p q
  · exact .inr (.inl ⟨j,t,rfl,w,(ite_eq_left t).symm⟩)
  exact .inl (.inr ⟨j,mem_sdiff.mpr ⟨m,t⟩,rfl,w,(ite_eq_right t).symm⟩)

theorem clear_out : give₀ ≤ post₀ := by
  rintro c i v (⟨j,m,rfl,w,rfl⟩|g)
  · exact .inr ⟨j,mem_univ _,rfl,w,ite_eq_left m⟩
  exact .inl (.inr g)

include res
theorem Reserve.room_more (z : Level.count x ≤ R)
    (size : ∀ c, #(Bundle.pool seed.packet c) ≤ 2 * Ridge.rows p q c) :
    ∀ c, (Mix.get add₀ c).1 ≤ S*Cloth.width K R c := by
  intro c
  refine (Ramp.Pocket.joined _ _ c).trans (le_trans ?_ (res.room c))
  rw [Ramp.Pocket.arm]
  exact Nat.add_le_add_left ((size c).trans
    (Nat.mul_le_mul_left _ (Ridge.local_width res.dims z p q c))) _

include owned
theorem Reserve.fresh_arm (Y : Fin N → Fin N → F) :
    Mix.Away (U ⊔ fieldRows s ξ Y) arms₀ := by
  intro c i v e d w
  have h := owned (Mix.all_wanted ((Mix.armShelf_mem seed.packet).mp w))
  rcases e with u|⟨j,_,rfl,_⟩
  · exact res.private_slot _ _ _ u h
  exact res.apart j h

theorem Reserve.kept : Mix.consistent post₀ := by
  have z := (checked (E:=E) (seed:=seed)).union (res.fixed_rows next₀) listed (res.fresh_arm owned next₀)
  rw [sup_comm (cargo E seed),sup_right_comm] at z
  exact z

theorem Reserve.next_index : Mix.Indexed add₀ post₀ := by
  apply Mix.Records.indexed _ (res.kept owned)
  rw [sup_right_comm]
  exact (res.unchanged _).union listed

theorem Reserve.out_index (w : Mix.Records M₁ give₀) : Mix.Indexed M₁ give₀ :=
  w.indexed (fun _ _ _ _ _ a b =>
    res.kept owned _ _ _ _ _ (clear_out (Y₀:=Y₀) _ _ _ a) (clear_out _ _ _ b))

theorem Reserve.updated : Mix.Indexed M₁ give₀ → Mix.Away keep₀ M₁ := by
  intro h c i v a d e
  obtain ⟨u,t⟩ := (h.records d i).mp e
  rcases t with ⟨j,m,rfl,w,rfl⟩ | ⟨m,_⟩
  · rcases a with g|⟨k,l,hk,_⟩
    · exact res.immutable _ _ _ g j rfl
    obtain rfl := res.inj (show (fun i : Fin N => ξ i.val) k =
      (fun i : Fin N => ξ i.val) j from hk)
    exact (mem_sdiff.mp l).2 m
  exact res.no_slot (res.intact _ _ _ a) (owned (Mix.all_wanted m))

theorem Reserve.next_immutable :
    ∀ c j v, fwd₀ c j v → ∀ i : Fin N, ξ i.val ≠ j := by
  rintro c j v (u|⟨u,_⟩) i
  · exact res.immutable _ _ _ u i
  rintro rfl
  exact res.apart _ (owned (Mix.all_wanted u))

end NR15.Flag.Aux.Vessel
