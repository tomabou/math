import NR53.InitLabPeriodCompactStock
import NR53.InitLabPeriodStrideRearmed
import NR53.InitLabPeriodBroadProgram
import NR53.GrebeFirstField
import NR53.TieLabFeedShelf
import NR53.TieLabFeedHandoff

/-! A compact directory preserves the exact search certificate, including the paid exits of all real cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
variable {rank t' j₀ : ℕ} {y' : Cabinet F}
  {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}
  {ℓ : Layout m S n}
variable {s₀ : Slim.Start F} {a₀ : Reading F}

theorem compact_station (g : Preserves n c s₀)
    (v : Stationed c b α₀ D d H t N ρ₀ y₀ y) :
    Stationed (compact c s₀) b α₀ D d H t N ρ₀ y₀ y := by
  let l := v.labels
  let p := v.prior
  refine ⟨⟨l.size,l.tags,l.depth,l.room,l.side⟩,?_,v.clock,v.order,v.sums,v.ids,
    ⟨p.count,p.depth,p.virtual,p.height,p.fixed⟩,v.clearance⟩
  exact Sheltered.retier v.partition v.order fun _ _ h r => capacity g r h

theorem compact_trace
    (v : Stock.Traceable R (others R g₀) y c t₁ b val₀ root Y₁) :
    Stock.Traceable R (others R g₀) y (compact c s₀) t₁ b val₀ root Y₁ := by
  obtain ⟨shape,u,z⟩ := v.casting
  exact ⟨v.branches,⟨shape,u,z.real,z.realAtom,z.pair,z.marks,z.cutAtom,z.cutShape,z.cutSide⟩,
    v.matrix,v.pins,v.outside,v.still,v.fixed,v.owners,v.prices⟩

theorem Live.compact (v : Live (a₁:=a₁) τ₁ y c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (g : Preserves n c s₀) :
    Live (a₁:=a₁) τ₁ y (Bound.compact c s₀) b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀ := by
  have st := compact_station g v.station
  have v₁ := compact_trace (s₀:=s₀) v.stage.image
  have z := v.window.launch st v₁ v.keys v.visible v.stage.request v.rows
  exact ⟨v.window,v.rows,st,v.resilient,z.1,v.visible,v.pin,v.keys⟩

end Bound
end

/-! At entry retain only the branch headers and the compressed source for the book. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
open Packing Skew Skew.Hubs Ledger
variable {a : Settings} {z : State F} {s : Slim.Start F} {board : Flip.Board F} {log₀ : Ledger.Log F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)}

theorem Broad.shelf (q : Current a A w L z) (r : Room a z N) (p : Rescan.Light z N)
    (b : Renew.Feed.DepthFit z N) :
    Renew.Feed.Shelf (Broad.clean a z).2 a.2.1.1 N (Broad.slots a z) :=
  Renew.Feed.shelf_sheet q.full q.ordered q.sums Broad.masked (Tight.refl q.valid.basis)
    (Broad.archive r p b)

def firstTurn (a : Settings) (z : State F) (s : Slim.Start F) (board : Flip.Board F)
    (log₀ : Ledger.Log F) : Turn F :=
  (((0,firstDepot a z),compact (entryStock a z) s,s,z.2.1.2.2,(board,z.2.1.2.1.2)),
    screened a z,(Period.limit a,a.1.1,z.1,Projection.params a),log₀)

theorem first_primed (v : Renew.Feed.Shelf z.2 a.2.1.1 N s) :
    Turn.Primed (firstTurn a z s board log₀) N := ⟨v.fits,rfl,v.book,v.tariff⟩

set_option maxHeartbeats 800000 in
theorem first_compact (u : Renew.Feed.Shelf z.2 a.2.1.1 N s)
    (v : Live (a₁:=z.1) τ (Projection.upper a z) (entryStock a z) z.2.1.2.2
      (Bottom.readPin (width z) (Projection.upper a z) (Wedge.home R)) (board,z.2.1.2.1.2)
      (Projection.params a) (a.2.1.1^12) (smallLimit a) N (Period.limit a) (a.2.1.1^2) 0
      (firstLabel (width z) (a.2.1.1^2) (cabinet z)) (cabinet z) R g μ (fun j => μ (ι j))) :
    let y := firstTurn a z s board log₀
    Live (a₁:=z.1) τ y.kit.sheet y.1.stock y.kit.addr
      (Bottom.readPin (width z) y.kit.sheet (Wedge.home R)) y.kit.table
      (Projection.params a) (a.2.1.1^12) (smallLimit a) N (Period.limit a) (a.2.1.1^2) 0
      (firstLabel (width z) (a.2.1.1^2) (cabinet z)) (cabinet z) R g μ (fun j => μ (ι j)) :=
  v.compact (preserves (a₀:=query a z) v.station.prior rfl (u.access _ _ _ _) rfl)

end Bound
end

end NR53.Branched.Rescan.Period
