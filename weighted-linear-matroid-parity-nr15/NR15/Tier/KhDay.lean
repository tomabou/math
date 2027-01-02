import NR15.Tier.KeDay
import NR15.Flag.LookGroup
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

open NR15.Marks NR15.Flag.Lookahead
variable {θ : Fin n → Bool} {X : Finset (Fin n)} {D₁ : I → Act F n}

theorem count_delta
    (a : NR53.Branched.Layout p S n) (sp : Space a c) (sep : c.Separate)
    (st : u₀.now c ρ π χ log j₀ D₀)
    (m : ∀ i ∈ Z, i ∈ c.zone) (turn : c.Changed ρ φ Z)
    (ch : Change (.refl _) u₀.base D₀ D₁ B Z)
    (names : Z.toFinset = X) (eq : J' = J ∆ project a c Z) :
    X.card ≤ 2*distance J J' + 2*Fintype.card I := by
  let pins := fun (i : I) => (D₀ i).pin
  let next := fun (i : I) => (D₁ i).pin
  have sub : X ⊆ (axes a J J').toFinset ∪ ((univ.image pins) ∪ (univ.image next)) := by
    intro i h
    have y : i ∈ Z := List.mem_toFinset.mp (names.symm ▸ h)
    by_cases o : i ∈ c.hidden
    · apply mem_union_right
      obtain ⟨j,v⟩ := st.2.1.all _ o
      have s : i ∈ Upper.turn (D₀ j).pin (D₁ j).pin := (ch.mask j i v).mp y
      unfold Upper.turn at s
      split at s
      · contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false] at s
      rcases s with rfl|rfl
      · exact mem_union_right _ (mem_image_of_mem next (mem_univ j))
      exact mem_union_left _ (mem_image_of_mem pins (mem_univ j))
    apply mem_union_left
    obtain ⟨⟨j,b⟩,rfl⟩ := (show i ∈ Set.range a.leg from sp.cover ▸ m i y)
    refine Set.mem_toFinset.mpr ⟨j,?_,b,rfl⟩
    rw [← change_eq,undo eq]
    exact (sp.visible sep turn m j b).mpr ⟨y,o⟩
  rw [← double a]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_univ.le)) (card_image_le.trans (card_univ.le))

theorem count_rows (n d : ℕ) (b : d ≤ n) :
    lights (rowBits n d) = d := by
  let e : {i : Fin n // rowBits n d i = true} ≃ Fin d := {
    toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
    invFun := fun j => ⟨⟨j.val,j.isLt.trans_le b⟩,decide_eq_true j.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem count_shifts
    (v : θ = switched (rowBits n d) (Z++W))
    (y : Z.toFinset = X) (b : lights θ = d) : X.card ≤ 2*d := by
  have a : X.card ≤ lights (Bands.colors n (fun j => decide (j < d))) + lights θ := by
    apply Rank.two_colors
    intro i h
    rw [v,switched,ite_eq_left (List.mem_append_left _ (List.mem_toFinset.mp (y.symm ▸ h)))]
    change rowBits n d i = true ∨ (!rowBits n d i) = true
    cases rowBits n d i <;> decide
  change X.card ≤ lights (rowBits n d) + lights θ at a
  rw [b] at a
  rw [two_mul]
  exact a.trans (Nat.add_le_add_right (Relaunch.black _ _) _)

theorem failed_size (solve : Book.Solver F) (job : Fast.Job F) (n : ℕ)
    (h : (Fast.trial solve job).1 ≠ true) :
    (NR53.Recovery.Mid.Fir.labels n (Fast.trial solve job)).card = 0 := by
  unfold Fast.trial Packing.Launch.answer at h ⊢
  split
  · rename_i b; rw [if_pos b] at h; exact False.elim (h rfl)
  rw [Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem (fun i y => Bool.false_ne_true ((labels_read n _ i).mpr y))

end NR15.Root.Solo.Direct
