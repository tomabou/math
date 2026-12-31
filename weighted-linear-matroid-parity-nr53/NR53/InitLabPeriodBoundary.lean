import NR53.InitLabPeriodStaged
import NR53.InitLabMixFee
import NR53.InitLabMixTests

/-! The recorded orientation, hidden shapes and parity predicates are carried through every compatible compression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

theorem all_trivial (α : Structure (Fin n)) : α.Pairs (fun _ _ => True) := by
  induction α with
  | void | pair => trivial
  | merge _ _ a b => exact ⟨a,b⟩
  | stretchBy _ _ a => exact a

theorem uniform_test :
    Tests (fun i j => s i = s j) (fun _ _ => True) X ↔ X.uniform s := by
  induction X with
  | real α =>
    change α.Pairs _ ↔ α.uniform s
    induction α with
    | void | pair => rfl
    | merge _ _ a b => exact and_congr a b
    | stretchBy _ _ a => exact a
  | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem fee_test :
    Tests (fun j i => (π i + π j) % 2 = 0)
      (fun l α => (Upper.cut l α).FitsLeaves π s) X ↔ X.FitsLeaves π s := by
  induction X with
  | real α =>
    change α.Pairs _ ↔ α.EvenFees π
    induction α with
    | void | pair => rfl
    | merge _ _ a b => exact and_congr a b
    | stretchBy _ _ a => exact a
  | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem labels_test :
    Tests (Refill.localName w.root)
      (fun l α => Refill.Labels w.root w.root (.cut l α)) X ↔ Refill.Labels w.root w.root X := by
  induction X with
  | real | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem lasting_test :
    Tests (fun _ _ => True) (fun l α => (Upper.cut l α).Lasting w.root s) X ↔
      X.Lasting w.root s := by
  induction X with
  | real α => exact iff_of_true (all_trivial α) True.intro
  | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem maps_test :
    Tests (fun _ _ => True) (fun l α => MapsCuts w (.cut l α)) X ↔ MapsCuts w X := by
  induction X with
  | real α => exact iff_of_true (all_trivial α) True.intro
  | cut => rfl
  | merge _ _ a b => exact and_congr a b
  | rise _ _ a => exact a

theorem Markers.along (u : Markers w c π s X) (g : Across X Y) : Markers w c π s Y := by
  refine ⟨uniform_test.mp (g.labels _ _ (uniform_test.mpr u.uniform)),
    labels_test.mp (g.labels _ _ (labels_test.mpr u.labels)),
    fee_test.mp (g.labels _ _ (fee_test.mpr u.fees)),
    lasting_test.mp (g.labels _ _ (lasting_test.mpr u.lasts)),
    maps_test.mp (g.labels _ _ (maps_test.mpr u.maps)),?_⟩
  rw [g.hidden,g.zone]
  exact u.cuts

/-! From a pairing involution on real leaves obtain the exact post-cut fees and keep the state inside virtual leaves unchanged. -/
structure Boundary (w : Casting n m) (c : Stock F) (μ : Fin n → Fin n) (L : Set (Fin n)) :
    Prop where
  large : ∀ i, c.virtual i.val = true → ¬TwoAxes (w.shape i).zone
  swaps : ∀ j ∈ L, c.virtual j.val ≠ true → ∀ i, i ≠ j → w.root i = j →
    μ j = i ∧ μ i = j

theorem Markers.large (u : Markers w c π s X) (e : Boundary w c μ L) : Spacious X := by
  refine tests_map (maps_test.mpr u.maps) (fun _ _ _ _ _ => True.intro) ?_
  intro l α b h
  obtain ⟨j,h,_,v,_⟩ := h
  intro i k d
  apply e.large _ ((u.cuts _).mp (b h)).2
  rw [v]
  exact ⟨i,k,fun _ h => d h⟩

theorem Markers.swaps (u : Markers w c π s X) (e : Boundary w c μ L) (a : X.zone = L)
    (g : Logbook xs X w.root π p s P A₀) :
    OnPairs (fun i j => μ i = j ∧ μ j = i) X := by
  have h : OnPairs (fun j i => Refill.localName w.root j i ∧ j ≠ i) X :=
    Mixed.transfer (labels_test.mpr u.labels) g.separate (fun _ _ x y => ⟨x,y⟩)
      (fun _ _ _ _ => True.intro)
  have v : OnPairs (fun j i => (Refill.localName w.root j i ∧ j ≠ i) ∧ j ∉ X.hidden) X :=
    Mixed.transfer h g.visible (fun _ _ x y => ⟨x,y.1⟩) (fun _ _ _ _ => True.intro)
  refine tests_map v ?_ (fun _ _ _ _ => True.intro)
  intro j h i d f
  exact e.swaps _ (a ▸ h) (fun t => f.2 ((u.cuts _).mpr ⟨h,t⟩)) _
    f.1.2.symm f.1.1.2.1

theorem Markers.posted (u : Markers w c π s X) (e : Boundary w c μ L) (a : X.zone = L)
    (g : Logbook xs X w.root π p s P A₀) :
    Markers w c (Fold.posted xs π) s X := by
  have v := u.swaps e a g
  have r := g.partners (u.large e) v
  have locked (i) (h : i ∈ X.hidden) : Fold.posted xs π i = π i := by
    rw [Fold.posted,(Mixed.untouched (g.external (u.large e)) r
      (i:=i) (fun z => z h)).2,add_zero]
  refine ⟨u.uniform,u.labels,fee_test.mp ?_,u.lasts,u.maps,u.cuts⟩
  refine Mixed.transfer (fee_test.mpr u.fees) v ?_ ?_
  · intro i j f b
    rw [Mixed.pair_sum r b.2 b.1]
    exact f
  intro l α h f
  exact Upper.FitsLeaves.congr f (fun i m => ⟨(locked _ (h m)).symm,rfl⟩)

end NR53.Branched.Rescan.Period
