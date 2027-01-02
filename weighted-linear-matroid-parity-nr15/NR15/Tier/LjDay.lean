import NR15.Tier.LhDay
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
variable {mk₀ : NR15.Chart.Marks F}

variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}
variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
variable {ex : NR15.Exception.Solver.{ug} F}

def Forward (h : Pitch) (i : ℕ) (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (j : ℕ) (g : Part F n) (o : Mem Bool)
    (x : Entry F) (m : Stairs.Maps) (k₁ : ℕ) (mk : NR15.Chart.Marks F) : Prop :=
  ∃ (e : Fin n ≃ Fin n) (v : Parent F I n k (mates (layout (shift e t))))
    (D' : I → Act F n) (z : Part F n) (S' : Selection m₀),
    z.actual = x.1.1 ∧ Stairs.Mapped e m ∧
    Cargo.Frame (shift e t) A (markedCost w (oldMark p x.2.2)) dist v D' (oldMark p x.2.1) S'
      x.1.2.1 x.1.2.2 (j+1) h.rows h.N h.H h.a h.b (h.width 0) 0 z ∧
    Tag (shift e t) A (oldMark p x.2.1) S' v D' z mk ∧
    AgreeOn t J (oldMark p x.2.1) g.shape.hidden ∧
    Stairs.Move h e u g v z 0 0 ∧ LogSafe h (i+1) D' (j+1) ∧
    account (markedCost w (oldMark p o)) dist (oldMark p x.2.1) S' (v.due D') =
      account (markedCost w (oldMark p o)) dist J S (u.due D₀) ∧
    S' ⊆ S ∧ S'.card+2 = S.card ∧
    oldMark p x.2.2 = align (oldMark p x.2.1) (oldMark p o) (Tail.changed J (oldMark p x.2.1)) ∧
    k₁ ≤ 2*distance J (oldMark p x.2.1) + 2*Fintype.card I


set_option maxHeartbeats 3000000 in
theorem turn_tag
    (sz : Size p₁ n p m₀)
    (start : AtStart p₁ u₃ c₀ t₀ A' w₁ dist u₀ D₀ J S log side j₀ f x₀ o₀)
    (w : Config t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₁ J' S' log₁ (j₀+1) f₁)
    (off : Offer t₀ side p₁.N p₁.H p₁.a p₁.b (p₁.width 0)
      (24*X.card+8) f₁ f₁.grid f₁.cuts f₁.index mask (fun i => i ∈ X))
    (sig : f₁.Echo (fun L => Disjoint L f₁.shape.hidden) (↑X))
    (inv : Tidy.Invoice n f₁.chart (fun i => i ∈ X) (24*X.card+8))
    (travel : Travel p₁ (Equiv.refl _) f f₁ 0 0)
    (yes : Watch t₀ f₁.shape (↑X) o₀ o₁)
    (obs : Observe J' (oldMark p o₀) (oldMark p o₁))
    (ch : Change (.refl _) u₀.base D₀ D₁ B Z)
    (cost : account (markedCost w₁ (oldMark p o₀)) dist J' S' (u₀.due D₁) =
      account (markedCost w₁ (oldMark p o₀)) dist J S (u₀.due D₀))
    (sub : S' ⊆ S) (lost : S'.card + 2 = S.card)
    (hit : oldMark p x₁ = J') (mk : oldMark p o₁ = align J' (oldMark p o₀) (Tail.changed J J'))
    (count : lights f₁.bits = p₁.rows)
    (size : X.card ≤ 2*distance J J' + 2*Fintype.card I)
    (fee : (4*p₁.a+14)*(24*X.card+8) ≤ p₁.H*mass₀)
    (tg : Tag t₀ A' J' S' u₀ D₁ f₁ mk₀)
    (agree : AgreeOn t₀ J J' f.shape.hidden)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (dt : 0 < δ₀) :
    let y := dispatchAt n p₁.rows p₁.N p₁.H p₁.a p₁.b (p₁.width 0) f₁.actual log₁ m₀ side mask
    fare ex solver δ₀ n p₁.rows p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) 1 (p₁.far 0+2)
      X.card (24*X.card+8) mass₀ (j₀+1) y o₀ o₁ ∧
    Forward p₁ u₃ t₀ A' w₁ dist u₀ D₀ J S j₀ f o₀
      (raised ex solver n p₁.rows p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (p₁.far 0+2)
        y o₀ x₁ o₁) y.order X.card
      (ink ex solver n p₁.rows p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (p₁.far 0+2)
        y.next o₀ x₁ o₁ mk₀) := by
  have pts := p₁.sizes (Nat.zero_le _)
  have h₀ := sz.lim.side
  obtain ⟨bill,u,D',z,st,due,lift,out,fr,tag₁,trans⟩ :=
    move_tag (k₁ := X.card) ex w off (across start.2.2.1 travel) sig yes obs inv
      (setCard X _ (fun _ => Iff.rfl)) count sz.ambient sz.lim sz.room
      sz.scale sz.sc sz.cap (by omega) (by omega) (by omega) (by omega) fee tg hit iss hs sz.even dt
  refine ⟨bill,_,u,D',z,S',out,Cargo.black_indices n f₁.lit,?_,?_,?_,⟨Cycle.extension _ _,st,travel.trans trans⟩,
    (start.2.2.2.bump ch).moved lift,?_,sub,lost,?_,?_⟩
  · dsimp only [raised]
    rw [hit]
    exact fr
  · dsimp only [raised]
    rw [hit]
    exact tag₁
  · dsimp only [raised]
    rw [hit]
    exact agree
  · dsimp only [raised]
    rw [hit,due]
    exact cost
  · dsimp only [raised]
    rw [hit]
    exact mk
  dsimp only [raised]
  rw [hit]
  exact size

end NR15.Root.Solo.Direct


