import NR15.Root.MdPopLength
import NR15.Root.MdPopPaint
import NR15.Root.MdPopHarbor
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

variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
theorem withhold
    (birth : Birth hp₀ i R₅ old₀ D₂ m₂ book₀ P₀ born f base stub active flags)
    (size : Conditions hp₀ i n p r B₀)
    (safe : LogSafe hp₀ m₃ D₂ m₂)
    (dt : 0 < δ) (δ₁ : δ ≤ 1) (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (cfg : Config task A w L P₀ D J S log j₀ g)
    (tag : Marked task A J S P₀ D g tag₁)
    (faces : SeenAt task J g) (prior : Shadow hp₀ i task J g f deck)
    (given₁ : Given task side₀ g)
    (hot : Stowed g (np) (hp) (ap) (bp) (width₇))
    (good : Usable hp₀ c₀ i g)
    (first₀ : FirstOn g.bits g.shape.hiddenᶜ) (sc : g.Left)
    (j : 5 * NR15.Root.Rank.lights g.bits + j₀ + 1 ≤ (hp)*(hp))
    (count : NR15.Root.Rank.lights g.bits = (dp))
    (touch : ∀ l, (D l).touched.ncard ≤ j₁)
    (fixed : Nested.Cycle.FixedOn P₀.base e)
    (order : mates (Branched.layout task) = Nested.Cycle.pairs e rel₀)
    (trip : Travel hp₀ e born g (hp₀.height i) T₀)
    (lit : Lit (np) (hp) (hp₀.far i+2) (Branched.layout task) g X J)
    (paid₁ : Tidy.LowInvoice n g.chart (mark₁) L₁ (np) (hp) (ap) g.lit)
    (paid₂ : Tidy.Invoice n g.chart (mark₁) L₂)
    (a₀ : Ahead o n p r (dp) (np) (hp) (ap) (bp) (width₇) g f log book₀ side₀ stub active flags)
    (hx : oldMark p o.start = X) (hy : oldMark p o.now = J)
    (back : ∀ l, Shipment.Charge o.trip δ (opening δ (np) (hp) (width₇) j₁ B₀ l))
    (mapped : Mapped e o.trip.data.2.2.2) :
    ∃ d₁, d₁ ≤ 2*(dp) ∧ Ready o δ solver C (price δ hp₀ i j₁ B₀ L₁ d₁) ∧
      Finished hp₀ i o solver task A w L R₅ old₀ T₀ m₂ m₃ X J S (P₀.due D)
        (L₁+32*d₁) (L₂+32*d₁+(extra₇)) d₁ deck tag₁ := by
  refine ⟨(delta₇).card,?_⟩
  obtain ⟨claim,_,_⟩ := birth.reserve.toCold.decide cfg.stock hot dt ok
  obtain ⟨z,Y,W,K,E,η,x',y',ans,u₀,heard,scene⟩ :=
    cfg.present birth.reserve hot fixed order claim lit
  have d₁ := good.shade hot size.depth
  have h₀ := good.before hot birth.level size.valid birth.narrow size.narrow
  have deep := good.after hot birth.level size.valid birth.narrow birth.reserve ans
  have rows := count.trans_le birth.lights.le
  obtain ⟨fare,test,deposit,due⟩ := ans.billing birth.reserve hot claim sc cfg.stock u₀ j d₁ rows
    size.shape dt δ₁ size.cap size.small size.large size.room birth.capture size.wide size.space
    h₀ size.limit touch birth.limit ok rfl
  obtain ⟨P',D',grid,D₀,p₀,bd,cfg',v,eq,ch,amt,bill⟩ :=
    ans.prepared birth.reserve hot claim sc u₀ j d₁ rows birth.capture size.wide size.space
      h₀ size.limit first₀ birth.first cfg given₁ lit paid₁ paid₂ good.low fixed order hx hy scene
  have news := ans.news hot birth.reserve birth.level birth.large good lit heard
    ⟨cfg'.legs.cover,cfg'.history.space.pairs⟩ rfl
  have tr := ans.closed_travel hot birth.reserve cfg.stock birth.chime fixed trip
  have travel : Move hp₀ e R₅ old₀ P' z 0 T₀ := ⟨order,bd,tr⟩
  have countZ := (ans.lit hot).trans count
  have bump : m₂+1 ≤ 10*((hp)*(hp)) := by have := birth.limit;have := size.rows;omega
  have hm : (mask₇) = (mask₇) := rfl
  have chosen₁ : (enumerate (o.chosen solver) o.dim).1 = (delta₇).card := by
    rw [a₀.dim,a₀.chosen_eq]
    exact claim.selected
  have mk := turn_mark tag cfg birth.capture fixed ans u₀ bd ch cfg'
  obtain ⟨vis,hidden⟩ := shadow_color faces prior birth.reserve cfg ans
  have fx (l : Fin n) (h : l ∈ z.shape.hidden) : e l = l := by
    rw [ans.covered.hidden birth.reserve.covers] at h
    obtain ⟨j,m⟩ := (birth.reserve.zone l).mp (f.shape.hidden_subset h)
    exact fixed j l m
  have len : (delta₇).card ≤ NR15.Root.Rank.lights (Bands.colors n f.lit) +
      NR15.Root.Rank.lights z.bits := NR15.Root.Rank.two_colors ans.colors.paint.marked
  rw [birth.reserve.ready.tray.tint,← birth.lights,countZ,← two_mul] at len
  refine ⟨len,?_⟩
  exact land v cfg' ⟨vis,mk⟩ hidden fx news bill deep size countZ dt bump (safe.bump ch) amt a₀
    (a₀.send_eq hm eq) travel mapped (a₀.mark hm eq ans claim given₁ hy)
    (opening_size ans birth.capture ch ⟨cfg'.legs.cover,cfg'.history.space.pairs⟩ rfl) chosen₁
    (a₀.charge hm eq size.scale.names size.cols (back _) fare test deposit due)

end Pop
end NR15.Root.Cargo
