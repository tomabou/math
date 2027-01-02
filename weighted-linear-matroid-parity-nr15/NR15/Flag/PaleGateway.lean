import NR15.Flag.PaleSatellite
import NR15.Flag.PaleTriplet
import NR15.Flag.PaleRecover
import NR15.Flag.WarmLegs
import NR15.Flag.WarmWage
import NR15.Flag.PublicDyad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}


open NR15.Tier NR53.Packing Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}
  {a : Fold.Slot x} {a' : Fold.Slot y}
  (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift r.sound r'.sound w σ a a')
  (legs : Legs x w σ P₀ P₁ code code')
  (calendar : Begins x A τ f pay s Y 0)
  {I : Ids} (L : Layout r.sound a I)
  {X X' : Brine.Request F}
  (bill : X.1.1 = (Slip.clear P₀,a.val,I))
  (bill' : X'.1.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "H₀" => (Fold.hub p₀ a)
local notation "H₁" => (Fold.hub p₁ a')
local notation "sat₀" => (Fold.Body p₀ a \ Fold.Core p₀ a)
local notation "sat₁" => (Fold.Body p₁ a' \ Fold.Core p₁ a')
namespace Ivory
open Ordered.Pale.Slip NR15.Run Numerical

variable {l : ℕ}

include bill r in
theorem fringe_labels :
    Tile.names (Brine.pass X).1.1 = (sat₀).image Fin.val := by
  have c : Fold.Names (Brine.pass X).1.1 sat₀ := by
    rw [Brine.pass,bill]
    exact (r.more a).fringe
  ext i
  constructor
  · intro e
    obtain ⟨k,h,rfl⟩ := mem_image.mp e
    exact c.get (mem_range.mp h)
  intro e
  obtain ⟨k,h,f⟩ := c.exists e
  exact mem_image.mpr ⟨k,mem_range.mpr h,f⟩

include r r' bill bill' g₀ a₀ t
theorem replay_contacts
    (h : X'.2.2.1 = Brine.recover (Brine.pass X,X'.2.1,w.1))
    (p : X'.1.2.1.1 = X.1.2.1.1)
    (safe : ∀ i < Bundle.count X.1.2.1.1,
      Bundle.name X.1.2.1.1 i ≠ (Brine.pass X').1.2.2)
    (inj : Function.Injective (fun i : Fin M => X'.2.1 i.val))
    (i : Fin N) (m : i ∈ sat₀) :
    (Brine.job X').2.2.1 (σ i).val = (Brine.job X).2.2.1 i.val := by
  have e (i) (h : i ∈ sat₀) : w.1 i.val = (σ i).val :=
    a₀.names i (t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp h).1)
  have b : Set.InjOn (X'.2.1 ∘ w.1) (Tile.names (Brine.pass X).1.1) := by
    rw [fringe_labels r bill]
    intro j u k v x
    obtain ⟨l,r,rfl⟩ := mem_image.mp u
    obtain ⟨s,q,rfl⟩ := mem_image.mp v
    simp only [Function.comp_apply,e l r,e s q] at x
    exact congrArg Fin.val
      (t.inj p₀ p₁ g₀ a₀ (mem_sdiff.mp r).1 (mem_sdiff.mp q).1 (inj x))
  rw [← e i m]
  exact Brine.recover_table (a:=Brine.pass X) (b:=Brine.pass X') h b p safe
    (by rw [fringe_labels r bill];exact mem_image_of_mem _ m)
    (by rw [fringe_labels r' bill', e i m];exact mem_image_of_mem _ (t.mapped_edge p₀ p₁ g₀ a₀ m))

end Ivory
end NR15.Flag.Aux
