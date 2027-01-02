import NR15.Tier.DkStorm
import NR53.FlipLast
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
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
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ζ ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {f : Fin n → Fin n} {P₀ : FamilyOut F (Fin n)}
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

open Prefixes
variable {J₂ : Selection p}

open NR53.Branched.Rescan.Renew
variable {w₁ : Fin p → ℤ} {o₀ o₁ : Mem Bool}

variable {solver : Sparse.Input F → Sparse.Stage F} {t₁ b₁ L₁ k₁ : ℕ}
  {ν : Fin n → Prop}
open NR15.Flag.StaticCost


open NR15.Root.Cargo

variable {ℓ mass₀ T₁ : ℕ} {side₀ : NR15.Flag.Macro.Migrate.EntryData F}

variable {W' : Pivot.Scroller F} {T₂ T₃ : ℕ} {gate : Set (Fin n) → Prop}

variable {g₀ : Cargo.Part F n} {κ κ₁ κ₂ : Replace.Packet F}
  {c₀ c₁ c₂ : Upper (Fin n)} {skip₀ : Set (Fin n) → Prop}

theorem regular_day (h : Cargo.Frame t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ g₀)
    (m : 2*(M₀*M₀) ≤ H) :
    Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ g₀.z g₀.grid g₀.cuts g₀.index
     g₀.shape g₀.root g₀.owner g₀.fees g₀.endFee (rowBits n d) g₀.offer g₀.op g₀.edge := by
  rw [← h.check]
  exact ⟨h.config.legs,⟨h.ready.ok,h.ready.tray.regular m,h.ready.lined⟩,h.config.stock,h.config.history⟩

theorem read_day (h : Cargo.Frame t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ g₀) :
    Glass.Access g₀.shape side₀.1 side₀.2.1 side₀.2.2.1 t₀ g₀.fees g₀.endFee (rowBits n d) g₀.edge := by
  rw [← h.check]
  exact h.given

theorem together
    (h : Clocked c₀ c₁ κ κ₁ s (fun _ => False) 0)
    (k : Clocked c₁ c₂ κ₁ κ₂ s skip₀ T₁) :
    Clocked c₀ c₂ κ κ₂ s skip₀ T₁ := by
  refine ⟨?_,k.separate,?_,?_⟩
  · intro l α v
    obtain ⟨b,y⟩ := k.back l α v
    exact h.back b α y
  · intro l α v i e
    obtain ⟨b,y,t,t₀⟩ := h.forward l α v i e
    obtain ⟨r,a,z,z₀⟩ := k.forward b α y i e
    have q := sub_eq_zero.mp (abs_nonpos_iff.mp t)
    have q₀ := sub_eq_zero.mp (abs_nonpos_iff.mp t₀)
    exact ⟨r,a,by rwa [← q],by rwa [← q₀]⟩
  intro w m i
  exact (k.bound w m i).trans (Nat.add_le_add_right (h.bound w (fun _ _ f => f.elim) i) _)

theorem staying
    (g : NR15.Flag.Macro.Grant t₀ sub d N H R a b₀ t ℓ mass₀ ν flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1
      c r ρ π τ Q A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' w₀ dist J ((layout t₀).restrict sub) c ρ π τ (signs (rowBits n d)) Q A₀ A
      (u₀.op D₀) (u₀.charge c π))
    (cap : Accessible n d N H a b₀ M₀ t)
    (md : Margin c z.old T₁) :
    let out := NR15.Flag.Macro.stationary n d N H a flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1
    NR15.Flag.Macro.Static n d N H R a mass₀ (4*(b₀+1)+5+t) ν flags z V D p₀ side₀.1 side₀.2.1 side₀.2.2.1 ∧
    Landing t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ 0 c r z.old
      (fun _ => False) out.1 := by
  obtain ⟨run,m,e,f,z₀,h,r,_,_,size,cost,_⟩ := station_with_clock (side₀:=side₀) g w lg old s cap md
  exact ⟨run,m,e,f,z₀,h,r,size,cost⟩
end NR15.Root.Solo.Relaunch
