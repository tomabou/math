import NR15.Flag.GlassSlot
import NR15.Flag.StrokePrice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}

open NR15.Flag.Stroke
variable {U : Grid F} {sub : S ⊆ S₀}

theorem out (i : Fin n) :
    i ∈ protectedAxes (dummyRow e) (mate e) ↔ i ∉ realm e := by
  constructor
  · rintro ⟨j,⟨a,rfl⟩,h|h⟩
    · rw [h];exact gate_out _ _
    rw [h,mate_gate];exact unit_out _ _
  intro h
  obtain ⟨a,rfl|rfl⟩ := Restart.external h
  · exact ⟨gate e a,⟨a,rfl⟩,Or.inr (mate_gate _ _).symm⟩
  exact ⟨gate e a,⟨a,rfl⟩,Or.inl rfl⟩

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem flat (i : Fin n) (h : i ∉ realm e) : X.launch.2 i.val = blankPile F :=
  (v.live.tower i).trans (v.live.external_pile h)

theorem pins : Pins (dummyRow e) (mate e) (gate e) X.launch.1.2 := by
  refine ⟨fun i => ⟨i,rfl⟩,fun _ ⟨i,h⟩ => ⟨i,h.symm⟩,?_,?_⟩
  · simp only [mate_gate]
    exact unit_inj _
  intro i
  rw [mate_gate]
  exact v.names.one i

theorem aux : Auxiliary v.live.hubs (outputs f G) (dummyRow e) (mate e)
    (evalAt n X.launch.1.1.2) (Front.paint n X.start.1.1) := by
  change Auxiliary _ _ _ _ (evalAt n X.file.fees)
    (Front.paint n (Branched.start (Restart.depot X.file X.addr X.mark) 0).1.1)
  rw [v.live.price,Restart.paint]
  exact v.live.auxiliary

theorem mounted (dead : ∀ i : ↥S₀, i.val ∉ S → ∀ j, Spin.physical A (Units e i) j = 0) :
    Mounted e sub X.launch v.live.hubs (outputs f G) := by
  refine ⟨v.stack,v.aux,Subtype.val_injective,v.pins,?_,?_,dead⟩
  · intro j h
    exact (v.live.fee _).trans (v.live.quiet _ h)
  intro i h
  rw [v.flat i ((out i).mp h)]
  rfl

theorem branch (l : Prices d₀ t)
    (h : ∀ i, τ (Stroke.unit e sub i) = -(2*l.price i.val)) :
    Rates e sub X.launch l := fun i => (v.live.fee _).trans (h i)

end Open

end NR15.Flag.Glass
