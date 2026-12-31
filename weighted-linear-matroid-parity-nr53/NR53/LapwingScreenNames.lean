import NR53.LapwingSitesCut
import NR53.LapwingTrimTotal

/-! The saved cards are indexed by genuine real-pair labels. The original side is constant on pairs contained in each virtual cell. -/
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
open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}

theorem names_of_label (τ : Reprice.Task (Ordinary.Name m S₀) n) (i j : Fin n) :
    Recording.label τ i = Recording.label τ j ↔ τ.name i = τ.name j :=
  ⟨fun e => by simpa [Recording.label] using congrArg τ.name e,fun e => congrArg τ.snd e⟩

theorem ticket_identifies (τ : Reprice.Task (Ordinary.Name m S₀) n) :
    Credentials.Identifies (Branched.ticket τ) (Recording.label τ) := by
  intro j e m₀ i
  change τ.name j = .inl e at m₀
  change τ.name i = .inl e ↔ _
  rw [names_of_label,m₀]

theorem twin_real (u : Twin (Branched.layout τ) s) (v : i ∈ Restart.realm τ)
    (g : Recording.label τ i = Recording.label τ j) : s i = s j := by
  obtain ⟨k,y⟩ := (on_leg _).mp v
  have z := ((names_of_label τ i j).mp g).symm.trans y
  have t : s (τ.fst (.inl k)) = s (τ.snd (.inl k)) := u k
  rcases τ.pairs i y with rfl|rfl <;> rcases τ.pairs j z with rfl|rfl <;> first | rfl | exact t | exact t.symm

structure LowerFiles (τ : Reprice.Task (Ordinary.Name m S₀) n)
    (B₀ : Base V₀ n) (P₀ : V₀ → Tagged F (Fin n) (Fin m)) (x₀ : Cabinet F)
    (C₀ : Matrix (Fin n) (Fin n) F) (depth : V₀ → ℕ) where
  shape : V₀ → Spin.Structure (Fin n)
  lower : V₀ → Op
  orig : Original B₀ P₀ (Branched.ticket τ) (leafPrice n x₀) shape lower
  info : Witness B₀ x₀ C₀ (Recording.label τ) depth shape lower
  colors : ∀ g, (shape g).uniform B₀.side

theorem old_files
    (r : Ledger.Recipe B₀ x₀ C₀ (Recording.label τ) s₀ r₀ m D₀ H₀ stack depth
      (Branched.ticket τ) R₀ ν P₀)
    (u : Twin (Branched.layout τ) s₀) (t : ∀ g, B₀.area g ⊆ Restart.realm τ) :
    Nonempty (LowerFiles τ B₀ P₀ x₀ C₀ depth) := by
  obtain ⟨γ,U,h,w⟩ := r.original (ticket_identifies τ)
  refine ⟨⟨γ,U,h,w,?_⟩⟩
  intro g
  apply (w g).1.charge
  intro i m j _ e
  rw [← r.color]
  rw [(h.cards g).zone] at m
  exact twin_real u (t g m) e

def LowerFiles.atlas (o : LowerFiles τ B₀ P₀ x₀ C₀ depth) : Ledger.Atlas F V₀ n d m :=
  ⟨S₀,τ,B₀,P₀,leafPrice n x₀,o.shape,o.lower,univ.toList,nodup_toList _,
    by simp,o.orig,fun g => (o.info g).1,o.colors⟩

/-! The two occurrences of every original pair are read at the same address. The outer addresses are isolated only at the boundary. -/
section
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}

structure PairedRoots {n m d : ℕ} {S : Selection d} (τ : Reprice.Task (Ordinary.Name m S) n)
    (c : Stock F) (root : Fin n → Fin n) : Prop where
  flags : ∀ i j, Recording.label τ i = Recording.label τ j →
    c.virtual i.val = c.virtual j.val
  same : ∀ i ∈ Restart.realm τ, ∀ j, Recording.label τ j = Recording.label τ i → root j = root i
  ordinary : ∀ i ∈ Restart.realm τ, c.virtual i.val ≠ true →
    Recording.label τ (root i) = Recording.label τ i

theorem PairedRoots.named (g : PairedRoots τ c root)
    (cover : Y.zone = L) (zone : L = Restart.realm τ)
    (hid : ∀ i, i ∈ Y.hidden ↔ c.virtual i.val = true) :
    Wave.Named τ Y (isolate L root) := by
  refine ⟨cover.trans zone,?_,?_,?_⟩
  · rw [cover]
    exact fun i h => ite_eq_right h
  · rw [cover,zone]
    intro i m
    rw [isolate,ite_eq_left m,isolate,ite_eq_left (Restart.root_in m)]
    exact (g.same i m _ (Projection.label_fixed τ i)).symm
  rw [cover,zone]
  intro i e a
  rw [isolate,ite_eq_left e]
  exact g.ordinary i e (fun u => a ((hid i).mpr u))

end

end NR53.Branched.Rescan.Period
