import NR15.Tier.KjDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Direct
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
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
universe ug

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}


def entryAt (g : Part F n) (log : Binder F) (side : EntryData F) (x o : Mem Bool) : Entry F :=
  (liveAt g log side,x,o)

structure Size (h : Pitch) (n p m : ℕ) : Prop where
  rows : h.rows ≤ n
  ambient : m ≤ h.N
  even : Even n
  lim : Tilt.Limit n h.N h.H h.a h.b (h.width 0)
  room : 2*(h.width 0*h.width 0) ≤ h.H
  cap : Capacity n h.rows h.N h.H h.a h.b (h.width 0) 4
  scale : NR15.Flag.Macro.Scale n h.rows p h.N h.H 1 h.a h.b 0
  sc : Rail.Scale n h.rows p h.N h.H 1 h.b 0 0

def AtStart (h : Pitch) (i : ℕ) (c : Mem ℕ) (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (log : Binder F) (side : EntryData F)
    (j : ℕ) (g : Part F n) (x₀ o₀ : Mem Bool) : Prop :=
  Cargo.Frame t A (markedCost w (oldMark p o₀)) dist u D₀ J S log side j
    h.rows h.N h.H h.a h.b (h.width 0) 0 g ∧
  oldMark p x₀ = J ∧ Usable h c 0 g ∧ LogSafe h i D₀ j

def steps (n d p m₀ N H a b₀ M : ℕ) (x : Entry F) (ans : Packing.Choice) : Stairs.Maps :=
  (migrate n d p m₀ N H a b₀ M x ans (receiptAt N H a M x ans)).order

def Advanced (h : Pitch) (i : ℕ) (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (j : ℕ) (g : Part F n) (o : Mem Bool)
    (x : Entry F) (m : Stairs.Maps) (k₁ : ℕ) : Prop :=
  ∃ (e : Fin n ≃ Fin n) (v : Parent F I n k (mates (layout (shift e t))))
    (D' : I → Act F n) (z : Part F n) (S' : Selection m₀),
    z.actual = x.1.1 ∧ Stairs.Mapped e m ∧
    Cargo.Frame (shift e t) A (markedCost w (oldMark p x.2.2)) dist v D' (oldMark p x.2.1) S'
      x.1.2.1 x.1.2.2 (j+1) h.rows h.N h.H h.a h.b (h.width 0) 0 z ∧
    Stairs.Move h e u g v z 0 0 ∧ LogSafe h (i+1) D' (j+1) ∧
    account (markedCost w (oldMark p o)) dist (oldMark p x.2.1) S' (v.due D') =
      account (markedCost w (oldMark p o)) dist J S (u.due D₀) ∧
    S' ⊆ S ∧ S'.card+2 = S.card ∧
    oldMark p x.2.2 = align (oldMark p x.2.1) (oldMark p o) (Tail.changed J (oldMark p x.2.1)) ∧
    k₁ ≤ 2*distance J (oldMark p x.2.1) + 2*Fintype.card I

theorem count (w : f.Ready N H a b₀ M₀) : f.chart.1 ≤ 10*n := by
  have t := (Stowed.ready w).long
  have p := NeZero.pos n
  omega

theorem across (us : Usable p₁ c₀ 0 f)
    (pa : Travel p₁ (Equiv.refl _) f f₁ 0 0) :
    Low p₁.N p₁.H (p₁.far 0 + 1) f₁.shape f₁.chart f₁.bits 0 := by
  have s : p₁.a+2 ≤ p₁.far 0 := by unfold Pitch.far;omega
  exact pa.low us.low (by omega) (by simp [Pitch.depth,Pitch.height])

end NR15.Root.Solo.Direct

