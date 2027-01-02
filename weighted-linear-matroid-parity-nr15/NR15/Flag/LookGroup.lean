import NR15.Flag.LookOpen
import NR15.Root.MdFolioGroups
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

theorem Lit.beginning [NeZero n] (ok : g.Valid) (N H x : ℕ) (leg : Layout p S n)
    (X : Selection p) : Lit N H x leg g X X := by
  refine ⟨.initial ..,ok.tape.applyCheck ?_⟩
  intro o L π y s l j w G c
  refine ⟨c,?_⟩
  rintro _ ⟨i,_,j,h,_⟩
  simp at h

theorem double (leg : Layout p S n) (X J : Selection p) :
    (axes leg X J).toFinset.card = 2*distance X J := by
  rw [axes_eq,card_image_of_injective _ leg.pair,card_product,←changed_card,change_eq,mul_comm]
  rfl

variable [NeZero n] {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
    {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
    {X₀ X₁ : Grid F} {W : List (Fin n)} {t M₀ : ℕ}

variable (ans : Shown P entries t g u v start log stub mask Δ X₀ X₁ W)
  (hot : Stowed g N H a b M)
  (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
  (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)

include ans in
theorem opening_distance (s : Space leg v.shape) (eq : Y = J ∆ Nested.project leg v.shape W) :
    2*distance J Y ≤ Δ.card := by
  have m (j : Fin n) (h : j ∈ W) : j ∈ v.shape.zone := by
    rw [← ans.zones]
    exact g.shape.hidden_subset (ans.colors.source _ ((ans.sizes j).mp h))
  rw [← double leg]
  apply card_le_card
  intro i h
  obtain ⟨j,k,b,rfl⟩ := Set.mem_toFinset.mp h
  rw [←change_eq,undo eq] at k
  exact (ans.sizes _).mp ((s.visible ans.built.tape.clean.build.separate ans.change m j b).mp k).1

end NR15.Flag.Lookahead
namespace NR15.Root.Cargo

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o N H a b M : ℕ}
  {g : Part F n}

variable [NeZero n] {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
    {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
    {X₀ X₁ : Grid F} {W : List (Fin n)} {t M₀ : ℕ}

theorem Stowed.group_mass
    (v : Stowed g N H a b M)
    (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries) :
    Fintype.card V * a ≤ 2*(H*H) := by
  have holds (i : V) : big (Slice.sort N H a) (Bands.colors n g.lit) (P.base.area i) := by
    obtain ⟨_,_,j,b⟩ := st.2.1.hit i
    rw [Set.ext b.zone]
    exact v.deep j
  have t := mass_bound (Slice.sort N H a) _ _ P.base.apart holds
  change Fintype.card V * (N*a+1) ≤
      Cut.mass (Slice.sort N H a) (fun i : Fin n => g.lit i.val) Set.univ at t
  rw [Slice.whole_mass,NR15.Root.Rank.size_lights,v.tint] at t
  have m : NR15.Root.Rank.lights g.bits ≤ H*H := by have h := v.rows;unfold NR15.Root.Rank.lights;omega
  have w : n ≤ N := by have u := v.permit.space;omega
  have y : 0 < N := lt_of_lt_of_le (NeZero.pos n) w
  apply le_of_mul_le_mul_right _ y
  calc
    _ = Fintype.card V * (N*a) := by ring
    _ ≤ Fintype.card V * (N*a+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ _ := t
    _ ≤ H*H*N+N*(H*H) := add_le_add (Nat.mul_le_mul_right _ m) (Nat.mul_le_mul_right _ w)
    _ = _ := by ring

end NR15.Root.Cargo

