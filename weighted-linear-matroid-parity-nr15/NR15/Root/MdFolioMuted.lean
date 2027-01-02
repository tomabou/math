import NR15.Root.MdFolioRecord
import NR15.Root.MdFrame
import NR15.Root.MdFixed
import NR15.Root.MdQuietEq
import NR53.InitLabPeriodGateOld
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


open NR53.Branched.Rescan.Period.Bound
variable {X : List (Fin n)} {i : Fin n}
  {side₀ : EntryData F}

theorem toggle_pass (nodup : X.Nodup) (v : i ∉ X)
    (x : Ext F (Fin n → F)) :
    (Spin.toggle F X).symm (basisElt F i * x) =
      ((-1:F)^X.reverse.length) • (basisElt F i * (Spin.toggle F X).symm x) := by
  rw [Spin.inverse,Spin.inverse]
  have a := commute_all X.reverse (axis F i,0) x
  rw [swap_basis (List.nodup_reverse.mpr nodup),ite_eq_right (by simpa using v : i ∉ X.reverse)] at a
  simpa [Spin.act,basisElt] using a

theorem zero_signal
    (sg : Signal c ρ φ π χ (reads G E) (scalarRow K) Y X W)
    (u : i ∉ c.zone) (v : i ∉ Y++X)
    (r : ∀ x, E (basisElt F i * x) = basisElt F i * E x)
    (h : ∀ j, Spin.physical G i j = 0) :
    ∀ j, Spin.physical K i j = 0 := by
  have z : G.val (axis F i) = 0 := axis_zero h
  intro j
  have w : W.val (axis F i) (axis F j) = 0 := by
    by_contra t
    exact u (c.hidden_subset (Pivot.hidden (sg.residue.whereAt i j t)).1)
  have a : reads G E ((Spin.toggle F (Y++X)).symm (basisElt F i * basisElt F j)) = 0 := by
    rw [toggle_pass sg.nodup v,map_smul]
    have l (x) : reads G E (basisElt F i * x) = 0 := by
      change vac (G.C (E (basisElt F i * x))) = 0
      rw [r,basisElt,Form.expand,z,map_zero,LinearMap.zero_apply,add_zero,map_mul,vac_gen,zero_mul]
    rw [l,smul_zero]
  have b := not_not.mp (mt (sg.vacuum _).mpr (not_not.mpr a))
  change vac (K.C (W.C (gen F (axis F i) * gen F (axis F j)))) = 0 at b
  rw [W.two,w,map_zero,add_zero,K.two] at b
  simpa [Spin.physical,Form.table] using b


variable {J' : Selection p} {S' : Selection r} {book₁ : Binder F}
  {I₂ : Type} [Fintype I₂] [DecidableEq I₂] {k₃ m₃ : ℕ}
  {R₂ : Parent F I₂ n k₃ rel₁} {D₃ : I₂ → Act F n}

theorem access_signal
    (pre : Config task A w L P₀ D J S log j₀ g)
    (post : Config task A w L R₂ D₃ J' S' book₁ m₃ z)
    (access : Given task side₀ g)
    (sg : Signal z.shape θ z.owner π χ (reads g.medium E) (scalarRow z.medium) Y X W)
    (away : ∀ i, dummyRow task i → i ∉ Y++X)
    (r : ∀ i ∉ g.shape.zone, ∀ x, E (basisElt F i * x) = basisElt F i * E x)
    (eq : ∀ i, dummyRow task i → z.endFee i = g.endFee i)
    (even : ∀ j : ↥S₀, z.endFee (task.fst (.inr j)) % 2 = 0) :
    Given task side₀ z := by
  have u := pre.history.build
  have v := post.history.build
  refine ⟨⟨post.legs.cover,post.history.space.pairs⟩,post.history.outside,?_,
    fun i h => (eq i h).trans (access.zero i h),even,post.legs.blank,access.initial,
    access.marks,access.names⟩
  intro i d
  obtain ⟨j,rfl⟩ := d
  have q := (quiet_iff u.operator u.confined (pre.legs.right j) g.edge).mpr
    (access.silent _ ⟨j,rfl⟩)
  exact (quiet_iff v.operator v.confined (post.legs.right j) z.edge).mp
    (zero_signal sg (post.legs.right j) (away _ ⟨j,rfl⟩) (r _ (pre.legs.right j)) q)

theorem signal_margin
    (b₀ : Upper.Build true c ρ π τ χ Q A₀) :
    NR15.Flag.Lobby.Margin c ν 0 := by
  intro l α site
  have d := site.positive b₀
  obtain ⟨i,b⟩ := Ledger.site_nonempty b₀ site
  exact ⟨i,b,by omega⟩


end NR15.Root.Cargo
