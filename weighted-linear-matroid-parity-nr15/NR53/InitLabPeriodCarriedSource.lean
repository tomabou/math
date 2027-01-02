import NR53.InitLabPeriodCarried
import NR53.InitLabPeriodArrangedSource
import NR53.InitLabPeriodStaged

/-! The physical starting packet reflects the live virtual marker times and all clipped bounds. -/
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

open Ordinary Recovery.Extract Substitute.Pool
variable {b : Addr} {len : Mem ℕ} {D₁ : ℕ} {ticket₁ : Fin n → Fin m → Prop}
  {ρ : Fin n → ℕ} {old : Cabinet F}
namespace Bound

theorem carried_source
    (r : Physical w c (Wedge.home R) (Front.paint n x₀.1.1)
      (Stock.axisPrice n x₀) L Q t₁ C D₀.B f x₀)
    (z : Stacked R x₀ pieces)
    (q : Stationed c b ticket₁ D₁ d H t N ρ old x₀)
    (z₁ : Resilient n c H x₀)
    (l : PricesIn n c x₀ len) :
    Carried c.virtual (Stock.columns n x₀) H D₁ t len (extract (Roll.layer (c.strip x₀))) := by
  have mesh (j) (e : j ∈ centers (Wedge.home R) L) :
      Mesh c (Stock.columns n x₀) H (4*D₁+t) (piles n (c.strip x₀)) j (part (Wedge.home R) j) := by
    constructor
    · refine (r.scenes j e).tier r.cast.real (fun i _ => r.depth i) (r.encodes e)
        (fun i _ => by rw [Stock.strip_at r.width,clip_height]) ?_
      have o := q.order j
      rw [(Phys.printed z.root.data).1,e.2] at o
      exact o
    refine .inr ⟨?_,?_,fun i _ => spent q i⟩
    · have s₁ := trim_station q j
      rw [show currentPin n (c.strip x₀) = Wedge.home R from (Phys.printed z.root.data).1,e.2] at s₁
      exact s₁
    have o := z₁.trim q j
    rw [show currentPin n (c.strip x₀) = Wedge.home R from (Phys.printed z.root.data).1,e.2] at o
    exact o
  obtain ⟨xs,xs₀,m₀⟩ := collect_mesh (T:=fun i => Recover.forget (Q i))
    (Stock.strip_depth r.width r.depth) r.alive r.unused r.board.fixed (Stock.roll_shows c z)
    (fun k h => (r.sketch h).shelf r.cast.real) mesh
  refine ⟨_,xs₀,?_,?_⟩
  · intro i
    by_cases e : i ∈ L
    · exact m₀.policy _ e
    exact (unseen m₀.under e).2
  intro i v
  have m : i ∈ L := Classical.byContradiction fun h => r.outside i h v
  rw [m₀.cost i m]
  exact radius q l v

end Bound

end NR53.Branched.Rescan.Period
