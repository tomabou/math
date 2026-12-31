import NR53.LapwingTrimTotal
import NR53.TieLabBasisMove
import NR53.LapwingColumnsRow

/-! The gauge is supported on ordinary real pairs. It never mixes a surviving singleton with its dummy coordinate. -/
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
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}

theorem Unmixed.mates (u : Unmixed τ c μ)
    (g : i ∈ Restart.realm τ) (v : c.virtual i.val ≠ true) :
    Recording.label τ (μ i) = Recording.label τ i := by
  obtain ⟨k,y⟩ := (on_leg _).mp g
  have m (j) (a : τ.name j = τ.name i) (b : j ≠ i) :
      Recording.label τ (μ i) = Recording.label τ i := by
    have e : Recording.label τ j = Recording.label τ i := by rw [Recording.label,Recording.label,a]
    rw [u.visible _ g v j e b,e]
  rcases τ.pairs i y with h|h
  · apply m (τ.snd (.inl k))
    · rw [y];simp
    rw [h]
    exact (τ.diff _).symm
  apply m (τ.fst (.inl k))
  · rw [y];simp
  rw [h]
  exact τ.diff _

theorem axis_support (e : axisChange μ mp i j ≠ 0) (v : i ≠ j) : μ i = j := by
  by_contra h
  exact e (by simp [axisChange,byPair,axis,Ne.symm v,Ne.symm h])

theorem Unmixed.basis (u : Unmixed τ c μ) (h : IsUnit (axisChange μ mp)) :
    Repair.Actual.Forest.BasisMove (Branched.layout τ) (axisChange μ mp) := by
  refine ⟨h,?_⟩
  intro i j e
  by_cases b : i = j
  · exact .inl b
  have r := axis_support e b
  have t : i ∈ Restart.realm τ := by
    by_contra y
    exact b ((u.outer i y).symm.trans r)
  have d : c.virtual i.val ≠ true := fun y => b ((u.hidden i y).symm.trans r)
  obtain ⟨k,m⟩ := (on_leg _).mp t
  have same : τ.name j = τ.name i := by
    rw [← r]
    simpa [Recording.label] using congrArg τ.name (u.mates t d)
  have alt (i : Fin n) (v : τ.name i = .inl k) :
      ∃ b, i = (Branched.layout τ).leg (k,b) := by
    rcases τ.pairs i v with x|x
    · exact ⟨false,x⟩
    exact ⟨true,x⟩
  obtain ⟨b,h⟩ := alt i m
  obtain ⟨a,d⟩ := alt j (same.trans m)
  exact .inr ⟨k,b,a,h,d⟩

theorem partner_unmixed (a : Markers w c π s X)
    (zone : X.zone = Restart.realm τ)
    (flags : ∀ i j, Recording.label τ i = Recording.label τ j →
      c.virtual i.val = c.virtual j.val)
    (same : ∀ i ∈ Restart.realm τ, ∀ j, Recording.label τ j = Recording.label τ i →
      w.root j = w.root i) : Unmixed τ c (Mark.partner X w.root) := by
  refine ⟨flags,fun _ h => Mark.partner_virtual a h,fun i h => ?_,?_⟩
  · exact Mark.partner_out (by rwa [zone])
  intro i g v j h b
  exact Mark.partner_eq a (by rwa [zone]) (fun d => v ((a.cuts i).mp d).2) (same _ g _ h) b

/-! Each hidden fixed name denotes a cut of exactly the saved shape and duration. -/
section
open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}

structure PlacedCells (B₀ : Base V₀ n) (x₀ : Cabinet F) (depth : V₀ → ℕ)
    (w : Casting n m) (c : Stock F) (π : Fin n → ℤ) : Prop where
  flag : ∀ i, c.virtual i.val = true ↔ ∃ g, i ∈ B₀.area g
  key : ∀ g, ∀ i ∈ B₀.area g, w.root i = B₀.axis g
  shape : ∀ g, (w.shape (B₀.axis g)).zone = B₀.area g
  duration : ∀ g, w.duration (B₀.axis g) = lengthAt (x₀.2 (B₀.axis g).val) (depth g)
  old : ∀ g, ∀ i ∈ B₀.area g, π i = outside x₀ (depth g) i

end

end NR53.Branched.Rescan.Period
