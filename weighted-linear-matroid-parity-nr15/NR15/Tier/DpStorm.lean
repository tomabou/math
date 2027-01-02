import NR15.Tier.DmStorm
import NR53.FlipSelectPay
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

variable {ns ds ps Ns Hs as₀ bs Ms Rs ts times levels ks Ls : ι → ℕ}
  {xs : ι → Pivot.Scroller F} {us : ι → Addr} {hs : ι → Mem F} {az : ι → Mem ℕ}
  {os ys : ι → Mem Bool} {sides : ι → NR15.Flag.Macro.Migrate.EntryData F}


def soap (N H : ℕ) : ℝ := ((N:ℝ)+1)*((H:ℝ)*H+1)

theorem soap_one : 1 ≤ soap N H := by
  exact one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_left (by positivity))

theorem soap_small : (N:ℝ) ≤ soap N H := by
  exact le_trans (le_add_of_nonneg_right zero_le_one)
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

set_option maxHeartbeats 1400000 in
theorem paid_rinse (file : ∀ i, Pivot.Filed (xs i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
    (w : ∀ i, ns i ≤ Ns i) (p : ∀ i, ps i ≤ Ns i)
    (h : ∀ i, soap (Ns i) (Hs i) ≤ T i) (us : ι → Addr) :
    Paid F (fun i => (xs i,ns i,ps i,us i))
      (fun i => rinse (ns i) (ps i) (us i) (xs i)) T := by
  have b : Budget T := fun i => soap_one.trans (h i)
  have e (i) : (Ns i:ℝ) ≤ T i := soap_small.trans (h i)
  have s (i) : (xs i).1.width + Hs i*Hs i ≤ Ns i := by
    obtain ⟨_,y⟩ := file i
    have := y.space
    omega
  have l (i) : NR15.Compact.Size (xs i).1.board.2.1 (xs i).1.width ≤ Hs i*Hs i := by
    obtain ⟨_,y⟩ := file i
    have := y.few
    omega
  let X := fun i => (xs i,ns i,ps i,us i)
  let Z := fun i => covering (ns i) (ps i) (us i)
  have z : Fixed F (fun x : Pivot.Scroller F × ℕ × ℕ × Addr =>
    covering x.2.1 x.2.2.1 x.2.2.2) := by circuit
  have y := (z.paid X b).seq (Branched.paid_bits F Z b
    (fun i => (Nat.cast_le.mpr (p i)).trans (e i)) (fun i => by
      change ((0:ℕ):ℝ) ≤ _
      simpa using le_trans (by norm_num : (0:ℝ) ≤ 1) (b i))
    (fun i => (Nat.cast_le.mpr (w i)).trans (e i)))
  have r := Paid.input (F:=F) (a:=X) (T:=T)
  have d := r.fst.fst
  have z₁ : Fixed F (fun x : (Shelf F × Mem Bool) × ℕ =>
     x.1.2 x.2 || x.1.1.board.2.1 x.2) := by circuit
  have c (i) : ((xs i).1.width:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (le_trans (Nat.le_add_right ..) (s i))).trans (e i)
  have m := (d.pair y).seq (Fixed.left.fst.fst.fst.fst.payTab (.bit false) z₁ _ b c)
  exact ((d.pair m).seq ((Pivot.pay_discard (zs:=fun i => (xs i).1) s l
    (fun i => sealAt (xs i).1 (Branched.bits (Z i)))).mono h)).pair r.fst.snd

end NR15.Root.Solo.Relaunch
