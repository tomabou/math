import NR15.Tier.MaDay
import NR15.Tier.KuDay
import NR15.Flag.ShuttleKey
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Restore
open NR15.Root.Solo.Direct
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
universe ug
variable {F : Type} [Field F] [DecidableEq F] {ι : Type ug} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}


open NR53.Repair NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Branched.Restart
open NR15.Flag.Lobby Matrix
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}

open NR53.Branched.Rescan.Period.Bound
variable {book : Fin n → ℤ} {V' : Grid F}

variable {z₀ : Shelf F} {g : Pivot.Scroller F}
open NR53.Repair.Actual.Middle.Veil.Pinnacle

open NR15.Flag.Rail
open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
variable {L : TreeData} {paths : Locations m₀ L.1 (NR53.Forest.count L+1)}
    {φ₀ : Fin (NR53.Forest.count L+1) → ℕ}
    {wv : Mem ℤ} {a₂ : Mem ℕ} {h₂ : Mem F} {u₂ : Addr} {D₂ : Postorder.Split.Table}
    {R₀ : ℕ}

variable {t₁ : ℕ}
open Prefixes

open NR15.Root.Cargo NR15.Flag.Macro.Migrate NR15.Flag
open NR53.Branched.Rescan.Renew
variable {side : EntryData F} {f v₁ : Part F n} {ν : Fin n → Prop}
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Upper (Fin n)}
  {κ η : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {mk₀ : NR15.Chart.Marks F}

open NR15.Tenure NR15.Marks NR15.Flag.Lookahead
variable {deck₀ : Stairs.Deck F} {clocks clocks₁ E₃ : Mem ℕ}
  {ex : NR15.Exception.Solver.{ug} F} {X Y₀ : Selection p} {gate : Set (Fin n) → Prop}
  {p₁ : Pitch} {L₁ L₂ T₁ t₁ B₀ u₃ : ℕ}

open NR15.Flag.StaticCost NR15.Run
variable {x₄ : Direct.Storage F} {j₁ : Mem Bool} {T₀ : ℕ}


structure Conditions (h : Pitch) (n p i B : ℕ) : Prop where
  valid : h.Valid
  level : i < h.d
  space : 2*(h.width (i+1)*h.width (i+1)) ≤ h.H
  lim : Tilt.Limit n h.N h.H h.a h.b (h.width (i+1))
  even : Even n
  scale : Rail.Scale n h.rows p h.N h.H (h.width i) h.b (h.depth (i+1)) (h.span i)
  cap : Capacity n h.rows h.N h.H h.a h.b (h.width (i+1)) (h.depth (i+1)+(5*h.span i+4))
  far : h.far i + 4 ≤ B
  bound : B ≤ h.H

abbrev Request (F : Type) := Pitch.Key × ℕ × ℕ × ℕ × ℕ × Mem Bool × Mem Bool × Direct.Storage F

def request (h : Pitch) (n p i T : ℕ) (x₀ j₁ : Mem Bool) (x : Direct.Storage F) : Request F :=
  (h.key,n,p,i,T,x₀,j₁,x)

def runIf (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (h : Pitch) (n p i : ℕ) [NeZero n] (x : Direct.Storage F) (o : Mem Bool) : Direct.Storage F :=
  let u := repr ex solver n h.rows p h.N h.H h.a h.b (h.width (i+1)) (h.width i)
    (h.span i) (h.far i+4) x.1.1 x.2.2.1 o x.2.1 x.2.2.2
  ((u.1,x.1.2),x.2.1,o,u.2)

def apply (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (h : Pitch) (n p i T : ℕ) [NeZero n] (x₀ j₁ : Mem Bool) (x : Direct.Storage F) : Direct.Storage F :=
  if T < eligible p x₀ j₁ x.2.2.1 then
    runIf ex solver h n p i x (inspect p T x₀ j₁ x.2.2.1)
  else x

def price (δ : ℝ) (h : Pitch) (i B k L : ℕ) :=
  envelope δ h.N h.H (h.width (i+1) + h.width i*h.width i) B (k+L)

def tariff (δ : ℝ) (h : Pitch) (i B k L : ℕ) (hot : Prop) [Decidable hot] :=
  if hot then price δ h i B k L else envelope δ h.N h.H (h.width (i+1)) B 0

def Permit (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (h : Pitch) (n p i B k L : ℕ) [NeZero n] (x : Direct.Storage F) (o : Mem Bool) :=
  Conditions h n p i B ∧
  certificate ex solver δ n h.rows p h.N h.H h.a h.b (h.width (i+1)) (h.width i)
    (h.depth (i+1)) (h.span i) (h.far i+4) k L x.1.1 x.2.2.1 o

def Safe (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (h : Pitch) (n p i T B k L : ℕ) [NeZero n] (x₀ j₁ : Mem Bool) (x : Direct.Storage F) :=
  Conditions h n p i B ∧
  (T < eligible p x₀ j₁ x.2.2.1 → Permit ex solver δ h n p i B k L x (inspect p T x₀ j₁ x.2.2.1))

theorem Conditions.shape (u : Conditions p₁ n p i B₀) :
    Shape p₁.N p₁.H (p₁.width (i+1)) :=
  ⟨u.lim.active.trans_le u.lim.small,by have := u.lim.room;omega,u.lim.active⟩

theorem Conditions.soap (u : Conditions p₁ n p i B₀) (dt : 0 < δ₀) :
    Relaunch.soap p₁.N p₁.H ≤ price δ₀ p₁ i B₀ k₁ L₁ := by
  unfold price
  exact soap_bound ⟨u.shape.large,u.shape.room,le_trans u.shape.radius (Nat.le_add_right _ _)⟩ dt

theorem Conditions.fee (u : Conditions p₁ n p i B₀) (dt : 0 < δ₀) :
    Relaunch.bill δ₀ p₁.N p₁.H (p₁.width (i+1)) (p₁.width i) (p₁.far i+4) k₁ L₁ ≤
      price δ₀ p₁ i B₀ k₁ L₁ :=
  u.shape.envelope_restore dt u.far

end NR15.Root.Solo.Restore
