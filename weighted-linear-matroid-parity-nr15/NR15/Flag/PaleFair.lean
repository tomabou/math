import NR15.Flag.PaleCoupon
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

variable {δ price : ℝ} {u v : Hearth.Bid F}


include r r' bill bill' g₀ a₀ t in
theorem same_fringe :
    (Brine.pass X).1.1.1 = (Brine.pass X').1.1.1 := by
  have b : (Brine.pass X).1.1.1 = #(sat₀) := by
    rw [Brine.pass,bill]
    exact (r.more a).fringe.card
  have c : (Brine.pass X').1.1.1 = #(sat₁) := by
    rw [Brine.pass,bill']
    exact (r'.more a').fringe.card
  rw [b,c,← t.relocate_edge p₀ p₁ g₀ a₀]
  exact (card_image_of_injOn (fun _ h _ l =>
    t.inj p₀ p₁ g₀ a₀ (mem_sdiff.mp h).1 (mem_sdiff.mp l).1)).symm

include r r' bill g₀ a₀ t
theorem affordable (b : u.1.1.1.1.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
    (page : u.1.1.2.1 = Torch.paper P₁ a' (Mix.applyIds w.1 I) true)
    (same : u.1.1.1.1.2.1.1 = X.1.2.1.1)
    (spent : Hearth.spent δ u price) :
    Vessel.Warm.affordable (v,X,w.1) price := by
  have z := same_fringe r r' g₀ a₀ t bill b
  have e : Brine.capCost X = Brine.capCost u.1.1.1 := by
    rw [Brine.capCost,Brine.capCost,Tile.cells,Tile.cells,z,same]
  have q : (Brine.pass X).1.1.1 ≤ (Torch.seats u.1.1.2.1).1 := by
    have d : (Brine.pass u.1.1.1).1.1.1 = #(sat₁) := by
      rw [Brine.pass,b]
      exact (r'.more a').fringe.card
    rw [z,d,page]
    exact (card_le_card sdiff_subset).trans_eq (r'.more a').body.card.symm
  have n : X.1.1.2.2.1 ≤ Slip.weight (Brine.job u.1.1.1) := by
    let y := Slip.draft (Brine.job u.1.1.1)
    have g : X.1.1.2.2.1 = Batch.pairs y := by
      change _ = u.1.1.1.1.1.2.2.1
      rw [bill,b];rfl
    rw [g]
    change Batch.pairs y ≤ Batch.tally y
    unfold Batch.tally Batch.width;omega
  have helper (n : ℕ) (q : n ≤ Brine.cost u.1.1) : (n:ℝ) ≤ price :=
    (Nat.cast_le.mpr q).trans spent.1
  refine ⟨helper _ ?_,helper _ ?_,helper _ ?_,helper _ ?_⟩
  · rw [← same];unfold Brine.cost;omega
  · rw [e];unfold Brine.cost;omega
  · dsimp only; rw [z]; unfold Brine.cost;omega
  dsimp only; unfold Brine.cost;omega

end Ivory
end NR15.Flag.Aux
