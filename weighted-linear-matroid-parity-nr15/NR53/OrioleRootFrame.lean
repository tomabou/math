import NR53.OrioleRootOwners
import NR53.OrioleRootReload

/-! Assemble the saved view, exact field representation, paid price array and split address array into a single traceable input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}

open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff

namespace Bottom

def readPin (n : ℕ) (x : Cabinet F) (a : Fin n → Fin n) :=
  pin (piles n x) a

def shadesAt (ℓ : Layout m q n) (c : Stock F) (x : Cabinet F) (a : Fin n → Fin n) :=
  Mark.color ℓ (readPin n x a) {i | c.virtual i.val = true} (leafPrice n (c.strip x))

theorem frame
    (t : Stacked R x₀ pieces) (v₀ : Phys.View C root (piles n x₀) (Wedge.home R) D₀.B f)
    (b₀ : Flip.Encodes y₀.1 C (Stock.columns n x₀))
    (g : AllGates D₀ g₀) (loc : Names ℓ b)
    (sz : c.1.1.1 = n) (a₁ : ∀ i : Fin n, Pile.Sums i.val (piles n x₀ i))
    (out : ∀ i ∉ Stock.scope R (others R g₀), c.virtual i.val ≠ true)
    (st : ∀ i ∉ Stock.scope R (others R g₀), (piles n x₀ i).2.1 = 0)
    (h₀ : Mark.Cuts (readPin n x₀ (Wedge.home R)) {i | c.virtual i.val = true}
      (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1) shape span₀)
    (h₁ : Mark.Plain ℓ {i | c.virtual i.val = true}
      (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1)) :
    Stock.Traceable R (others R g₀) x₀ c (shadesAt ℓ c x₀ (Wedge.home R)) b (names x₀)
      (readPin n x₀ (Wedge.home R)) (refresh (c.strip x₀) y₀) := by
  have y := name_spec t.root.data g v₀
  refine ⟨⟨pieces,t⟩,⟨shape,span₀,?_⟩,⟨C,f,view v₀,b₀⟩,fun i _ => (read v₀ i).1,
    out,st,fixed v₀,y,refresh_values t sz a₁⟩
  exact h₀.scoped h₁ loc y (fun _ => Iff.rfl)
    (fun i h => Classical.byContradiction fun a => out i a h)

end Bottom

end NR53.Branched.Rescan.Period
