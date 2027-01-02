import NR15.Flag.HearthSend
import NR15.Flag.EntryOutlet
import NR15.Flag.PaletteIndexPay
import NR15.Flag.PaletteReal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Chamber
open NR53 NR53.Phys NR53.Front NR53.Phys.Bands Finset Module NR15.Run
open NR15.Root NR15.Tier NR15.Flag.Ordered NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n k K M r h J S L : ℕ} {U : Type}
    {x : Cabinet F} {Y : Publication F N (Fin m)}
    {τ : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {A : Matrix (Fin N) (Fin N) F} {alt : NR53.Skew.Alt A}
    {p : Level.Sound N x} {q : Fold.Slot x} {δ : ℝ}

variable {a b : Cell F N m} {c d : Bool} {G : Grid F}
    {i : Fin N} {j : ℕ} {v : Fin N → F}
    {Ψ : ℕ → Dual F (Fin N → F)}

open Station.Menu
variable {l : ℕ} {e : Station.Stroke F N} {P : Page F} {W : Torch.Page F}
  {ξ : Mem ℕ} {T : Finset (Fin N)}
local notation "here₀" => (node x E a)
local notation "next₀" => (node x E b)
local notation "ids₀" => (Mix.applyIds ξ (Torch.seats W))
local notation "tests₀" => (Torch.audience q d)
local notation "arms₀" => (Zone.arms K (Ridge.rank p q))

variable {N₀ R : ℕ}
local notation "cap₀" => (S*h)
local notation "width₀" => (S*Ridge.rows p q false)
local notation "rate₀" => (Replay.instant δ cap₀ L width₀)
local notation "job₀" => (atStage e P b W ξ q d cap₀ l)



variable {Z Z₁ : TagTree.Array} {u : Hearth.Seal F}
open Hearth
local notation "due₀" => (due δ K R h S L p q)


open Ordered.Bottom
variable {M₀ : Fold.Panel F} {ι : Type} {w : ι → ℝ}
    (r₀ : Profile M₀ x τ f)
    (cal : Begins x A τ f pay s Y 0) (inc : Growing N x 0)
    (dye : Paint x s)

abbrev Entry (F : Type) := (Fold.Panel F × ℕ) × Bundle.Packet
def card (v : Entry F) : Card :=
  (v.2,Palette.remap (swatch v.1 v.2))

theorem paid_card {e : ι → Entry F} (h : Budget w)
    (front : ∀ i, ((swatch (e i).1 (e i).2).1.1.1:ℝ) ≤ w i)
    (count : ∀ i, (Bundle.count (e i).2:ℝ) ≤ w i) :
    Paid F e (card ∘ e) w := by
  have g : Fixed F (fun j : Entry F => swatch j.1 j.2) := by circuit
  exact Paid.input.snd.pair ((g.paid e h).seq (Palette.paid_remap h front count))

local notation "result₁" => (card ((M₀,(Fin.val q)),Cell.packet b))
local notation "record₁" => (swatch (M₀,(Fin.val q)) (Cell.packet b))
local notation "charge₁" => (due δ K R h S L (Profile.sound r₀) q)
include r₀
variable (ok : Live x Y s b) (top : b.level = Fold.top q) (hub : b.pivot = Fold.hub r₀.sound q)
    (cap : Means δ r₀.sound K R h S L J l)
    (t : Bundle.Resides b.data b.packet Fin.val Z b.limit k)

include ok top hub t cal inc dye in
theorem issued_card :
    ∃ θ, Ordered.Manifest x Y s (Fold.top q) (Fold.hub r₀.sound q) b.data
      result₁ Z b.limit k θ := by
  have v : AtCell x Y s (Fold.top q) (Fold.hub r₀.sound q) b.data := by
    rw [← top,← hub]
    exact ok.inside
  obtain ⟨θ,u⟩ := r₀.position ok.stores dye v cal inc
  refine ⟨θ,v,t,?_⟩
  change Positioned _ _ _ _ (Palette.remap record₁) _
  rw [swatch_eq r₀]
  exact u

include cap in
theorem body_due : ((record₁).1.1.1:ℝ) ≤ charge₁ := by
  rw [swatch_eq r₀]
  exact (Nat.cast_le.mpr (r₀.more q).body.card.le).trans cap.rows

include cap ok top hub in
theorem packet_due : (Bundle.count b.packet:ℝ) ≤ charge₁ := by
  rw [ok.stores.len]
  have u := ok.inside.width (S:=Fold.Body r₀.sound q) (by
    rw [top,hub]
    exact fun _ => Fold.in_body.mpr)
  exact le_trans (Nat.cast_le.mpr ((Nat.le_succ _).trans u)) cap.rows

end NR15.Flag.Aux.Chamber
