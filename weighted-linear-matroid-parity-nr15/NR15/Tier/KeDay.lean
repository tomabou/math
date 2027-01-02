import NR15.Tier.KdDay
import NR15.Marks.Moved
import NR15.Marks.Panel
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


structure Watch (t₀ : Reprice.Task (Ordinary.Name p S₀) n) (c : Upper (Fin n))
    (Δ : Set (Fin n)) (o₀ o₁ : Mem Bool) : Prop where
  covered : Δ ⊆ c.zone
  allowed : Checked t₀ c o₀ o₁ Δ
  both : ∀ j : Fin p, ∀ b : Bool, (layout t₀).leg (j,b) ∈ Δ →
    (layout t₀).leg (j,b) ∉ c.hidden → (layout t₀).leg (j,!b) ∈ Δ

theorem Watch.closed (w : Watch t₀ c Δ o₀ o₁) (q : Space (layout t₀) c)
    (h : S ⊆ S₀) (i : Fin n) (v : i ∈ Δ) (y : i ∉ c.hidden) :
    localPeer ((layout t₀).restrict h) c i ∈ Δ := by
  obtain ⟨⟨j,b⟩,rfl⟩ := q.cover ▸ w.covered v
  rw [localPeer,ite_eq_right y]
  change ((layout t₀).restrict h).peer (((layout t₀).restrict h).leg (j,b)) ∈ Δ
  rw [Branched.Layout.peer_leg]
  exact w.both _ _ v y

theorem Watch.moved (w : Watch t₀ c Δ o₀ o₁) (u : UpperFrame e.toEmbedding c ζ) :
    Watch (shift e t₀) ζ (e ⁻¹' Δ) o₀ o₁ := by
  refine ⟨fun i h => u.full.mem.mpr (w.covered h),NR15.Marks.shift_checked w.allowed u,?_⟩
  intro j b
  change e (e.symm ((layout t₀).leg (j,b))) ∈ Δ →
    e.symm ((layout t₀).leg (j,b)) ∉ ζ.hidden →
    e (e.symm ((layout t₀).leg (j,!b))) ∈ Δ
  simp only [Equiv.apply_symm_apply]
  intro l z
  exact w.both _ _ l (fun m => z (u.hidden.mpr (by simpa using m)))

theorem watch (s : Space (layout t₀) c) (q : c.Separate)
    (l : c.Changed ρ φ Z) (m : ∀ i ∈ Z, i ∈ c.zone)
    (u : ∀ i, i ∈ Z ↔ i ∈ Δ)
    (g : oldMark p o₁ = align J' (oldMark p o₀) (project (layout t₀) c Z)) :
    Watch t₀ c Δ o₀ o₁ ∧ Observe J' (oldMark p o₀) (oldMark p o₁) := by
  have r := s.visible q l m
  refine ⟨⟨fun i y => m i ((u i).mpr y),?_,?_⟩,by rw [g];exact observe_align ..⟩
  · intro j h b
    rw [g] at h
    obtain ⟨y,k⟩ := (r j b).mp (NR15.Marks.listed h)
    exact ⟨(u _).mp y,m _ y,k⟩
  intro j b h o
  exact (u _).mp ((r j (!b)).mp ((r j b).mpr ⟨(u _).mpr h,o⟩)).1

def nextJ (p : ℕ) (side : EntryData F) (x₀ flips hidden : Mem Bool) :=
  NR15.Marks.replace p side.1 x₀ flips hidden

def nextO (p : ℕ) (x₀ x₁ o₀ : Mem Bool) :=
  NR15.Marks.notify p x₀ x₁ o₀ (fun _ => true)

theorem nextO_eq (a : oldMark p x₀ = J) (b : oldMark p x₁ = J') (o₀ : Mem Bool) :
    oldMark p (nextO p x₀ x₁ o₀) = align J' (oldMark p o₀) (Tail.changed J J') := by
  rw [nextO,NR15.Marks.notified,NR15.Marks.include_all,a,b]

end NR15.Root.Solo.Direct
