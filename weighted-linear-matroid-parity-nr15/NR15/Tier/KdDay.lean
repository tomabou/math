import NR15.Tier.KcDay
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
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Fin n → Bool}
  {κ η : Replace.Packet F}


def cleaned (f : Part F n) (live : Mem Bool) : Part F n :=
  let R := remaining f.shape f.bits
  let m := sealAt f.z live
  ⟨wash f.z m,gone f.z.width f.grid f.z.board.2.1 m,f.cuts,f.index,f.shape,f.root,
    f.owner,zeroAt R f.fees,zeroAt R f.endFee,f.bits,f.offer,f.op,Nested.shut R f.edge⟩

theorem unflagged (u : f.Valid) (i : ℕ) (p : i < f.chart.1)
    (t : f.bits = switched (rowBits n d) (Z++W))
    (out : ∀ i ∈ W, i ∉ f.shape.zone)
    (marks : ∀ i, ν i ↔ i ∈ Z) (h : ¬NR15.Reel.flagged f.chart ν i) :
    FirstOn f.bits (Old.area n f.chart i) := by
  apply (front d Set.univ).inherited (Set.subset_univ _)
  intro j q
  have m : j ∈ f.shape.zone := u.tape.taped.span.inside i (Nat.zero_le _)
    (by rw [zero_add,← u.length];exact p) j q
  rw [t,switched,ite_eq_right]
  intro y
  exact (List.mem_append.mp y).elim (fun w => h ⟨_,q,(marks _).mpr w⟩)
    (fun w => out _ w m)

theorem coverage (h : Seats t₀ S c s) (v : Branched.Names (layout t₀) u₂) (i : Fin n) :
    Branched.bits (Relaunch.covering n p u₂) i.val = true ↔ i ∈ c.zone := by
  have q (k : ℕ) (g : k < p) :
      Branched.diff p ((fun _ => true),fun _ => false) ((fun _ => false),fun _ => false) k = true := by
    rw [Branched.diff,tab_in _ _ g]
    rfl
  rw [h.cover]
  simp only [Branched.bits,Relaunch.covering,Branched.united,tab_in _ _ i.isLt,Bool.or_eq_true,scatter_spec]
  constructor
  · rintro ((⟨k,b,_,e⟩|⟨k,b,_,e⟩)|⟨k,b,_⟩)
    · exact ⟨(⟨k,b⟩,false),Fin.ext ((v.tip _).symm.trans e)⟩
    · rw [addr2,tab_in _ _ b] at e
      exact ⟨(⟨k,b⟩,true),Fin.ext ((v.other _).symm.trans e)⟩
    omega
  rintro ⟨⟨k,_|_⟩,rfl⟩
  · exact .inl (.inl ⟨_,k.isLt,q _ k.isLt,v.tip k⟩)
  exact .inl (.inr ⟨_,k.isLt,q _ k.isLt,by rw [addr2,tab_in _ _ k.isLt,v.other k]⟩)

theorem close (w : f.Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀)
    (a₂ : ∀ i : Fin n, side.2.2.1 i.val = (Recording.label t₀ i).val)
    (m₂ : Restart.Marks t₀ side.2.1) (b : Branched.Names (layout t₀) side.1)
    (h : Tilt.Limit n N H a b₀ M₀)
    (sz : f.chart.1 ≤ 10*n)
    (sorted : NR15.Canopy.Sorted n f.chart)
    (t : f.bits = switched (rowBits n d) (Z++W))
    (out : ∀ i ∈ W, i ∉ f.shape.zone)
    (marks : ∀ i, ν i ↔ i ∈ Z)
    (tracked : ∀ i : Fin n, mask i.val = true ↔ ν i)
    (invoice : Tidy.Invoice n f.chart ν ℓ)
    (signal : f.Echo (fun L => Disjoint L f.shape.hidden) Δ) :
    let z := cleaned f (Branched.bits (Relaunch.covering n p side.1))
    Config t₀ A' w₀ dist u₀ D₀ J S log j₀ z ∧
    Offer t₀ side N H a b₀ M₀ ℓ z z.grid z.cuts z.index mask ν ∧
    z.Echo (fun L => Disjoint L f.shape.hidden) Δ := by
  let z := cleaned f (Branched.bits (Relaunch.covering n p side.1))
  obtain ⟨v,cl⟩ := w.sealed (coverage w.seats b)
  have a : z.Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ := v
  refine ⟨config a,offered a cl a₂ m₂ b h sz sorted tracked invoice
    (fun i e => unflagged w.scan.ok i e t out marks),?_⟩
  apply signal.adjust (Branched.sign_odd _)
  intro i e
  have m : i ∈ remaining f.shape f.bits := Or.inl e
  exact ⟨(ite_eq_left m).symm,(ite_eq_left m).symm,rfl,rfl⟩

end NR15.Root.Solo.Direct
