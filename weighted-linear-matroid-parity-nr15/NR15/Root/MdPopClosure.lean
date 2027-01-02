import NR15.Root.MdPopWithhold
import NR15.Root.MdPopRewind
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Front.Pile NR53.Phys.Reader.Collect.Balance



open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil
open NR15.Flag.Lookahead NR15.Flag.Lobby NR53.Branched.Restart
variable {X Y₀ : Selection p} {side₀ : EntryData F} {u₁ : Platform F} {ν₀ : Fin n → Prop}
   {t₁ L₁ L₂ : ℕ} {sub : S ⊆ S₀}
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

open NR15.Stairs
variable {o : Pop F} {start₀ now₀ : Mem Bool} {hp₀ : Pitch}
  {cell : Cell F} {g' : Part F n} {T₀ j₁ B₀ len₁ : ℕ}


variable {i : ℕ} {c₀ : Mem ℕ} {old₀ born z' : Part F n}
  {R₅ : Parent F I₀ n k₁ rel₀} {m₃ : ℕ}
  {R₀ : ℕ} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {grid : Grid F}
open NR15.Flag.StaticCost NR15.Flag.Tail

open NR15.Stairs

local notation "np" => hp₀.N
local notation "hp" => hp₀.H
local notation "ap" => hp₀.a
local notation "bp" => hp₀.b
local notation "width₇" => hp₀.width (i+1)
local notation "dp" => hp₀.rows
local notation "tp" => Pop.extent hp₀ i
local notation "qp" => quot (hp) B₀ k₂
local notation "rot" => ordered n z.lit
local notation "pkt" => dispatchAt n (dp) (np) (hp) (ap) (bp) (width₇)
    (carrier z grid D₀ p₀) log r side₀ mask


namespace Pop

variable {prev : ℤ} {log₁ : Binder F}
local notation "wp" => opening δ (np) (hp) (width₇) j₁ B₀ len₁
local notation "farep" => price δ hp₀ i j₁ B₀ L₁ len₁

local notation "mark₁" => (· ∈ NR15.Marks.axes (Branched.layout task) X J)
local notation "mask₇" => maskAt solver (np) (hp) (ap) (bp) (width₇) g f log active flags
local notation "delta₇" => NR53.Substitute.Pool.chosen n (mask₇)
local notation "depth₇" => hp₀.depth i
local notation "high₇" => Fintype.card I
local notation "extra₇" => 5*((high₇)*((depth₇)+1))

open NR15.Tenure

local notation "air" => popAt n p r (dp) (np) (hp) (ap) (bp) (hp₀.width i) (width₇)
    (liveAt g log side₀) cell start₀ now₀

variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
theorem closure
    (birth : Birth hp₀ i R₅ old₀ D₂ m₂ book₀ P₀ born f base stub active flags)
    (size : Conditions hp₀ i n p r B₀)
    (safe : LogSafe hp₀ m₃ D₂ m₂)
    (dt : 0 < δ) (δ₁ : δ ≤ 1) (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (v : Frame task A w L P₃ D J S log side₀ j₀ (dp) (np) (hp) (ap) (bp) (hp₀.width i) 0 g)
    (tag : Tag task A J S P₃ D g tag₁) (hidden : Masked hp₀ i task J g deck)
    (cell_eq : deck i = cell) (pos : Mapped e cell.1)
    (slot : cell.2 = NR15.Stairs.box f book₀ stub active flags)
    (fresh : Fresh hp₀.P hp₀.d c₀)
    (travel : Move hp₀ e P₀ born P₃ g (hp₀.height i) T₀)
    (clock : 0+T₀ ≤ hp₀.time c₀ i)
    (limit : LogSafe hp₀ j₁ D j₀)
    (cap : j₁ ≤ (hp)*(hp)/4)
    (lit : Lit (np) (hp) (hp₀.far i+2) (Branched.layout task) g X J)
    (paid₁ : Tidy.LowInvoice n g.chart (mark₁) L₁ (np) (hp) (ap) g.lit)
    (paid₂ : Tidy.Invoice n g.chart (mark₁) L₂)
    (setup : o = (air))
    (hx : oldMark p o.start = X) (hy : oldMark p o.now = J) :
    ∃ d₁, d₁ ≤ 2*(dp) ∧ Ready o δ solver C (price δ hp₀ i j₁ B₀ L₁ d₁) ∧
      Finished hp₀ i o solver task A w L R₅ old₀ T₀ m₂ m₃ X J S (P₃.due D)
        (L₁+32*d₁) (L₂+32*d₁+(extra₇)) d₁ deck tag₁ := by
  obtain ⟨e',g',D₁,fixed,mapped,given₁,fl,first,cfg,hot,sc,due,moved,a₀⟩ :=
    v.melt birth.inside travel.coupled slot pos size.scale size.up setup
  have count : NR15.Root.Rank.lights g'.bits = (dp) := by
    rw [fl.count,v.check]
    exact count_front size.scale.cap
  have j : 5*NR15.Root.Rank.lights g'.bits+j₀+1 ≤ (hp)*(hp) := by
    have := limit.1
    have := size.rows
    omega
  have bump : j₀ ≤ 10*((hp)*(hp)) := by omega
  have back (l : ℕ) : Shipment.Charge o.trip δ (opening δ (np) (hp) (width₇) j₁ B₀ l) :=
    v.backward_fee birth.inside travel.coupled slot pos size.scale size.up setup dt size.ambient bump
  have order : mates (Branched.layout (shift e' task)) = Nested.Cycle.pairs (e'.trans e) rel₀ := by
    rw [Nested.Cycle.extension,travel.order]
    rfl
  have trip : Travel hp₀ (e'.trans e) born g' (hp₀.height i) T₀ :=
    (travel.duration.trans (fl.ride v.ready.ok hot.ok)).more (max_le le_rfl (Nat.zero_le _)) le_rfl
  have good := Pop.used birth.fresh trip size.valid fresh birth.level (by simpa using clock)
  have mk := mark_flight tag fl travel.coupled fixed moved
  have faces := tag.face.shifted (φ:=e') (f:=g') (fun _ => fl.shape.hidden)
    (fun l => congrFun fl.tilt l)
  have prior := shadow hidden birth.reserve birth.level (e:=e)
    (by rw [cell_eq];exact pos) (by rw [cell_eq];exact slot) fl fixed cfg
  obtain ⟨d₁,len,hb,hf⟩ := withhold birth size safe dt δ₁ ok cfg mk faces prior given₁
    hot good first sc j count
    (limit.moved moved).2 fixed order trip (lit.shift fl hot.ok hot.strong)
    (fl.low_account v.ready.tray.tint hot.tint paid₁) (fl.account paid₂) a₀ hx hy back mapped
  rw [due] at hf
  exact ⟨d₁,len,hb,hf.undo⟩

end Pop
end NR15.Root.Cargo
