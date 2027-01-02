import NR15.Tier.HcStorm
import NR15.Root.MdSoundBond
import NR15.Tier.DcStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open NR15.Tier.Track NR15.Root NR15.Root.Slice NR15.Root.Weave
open NR53.Repair.Actual.Middle.Veil NR53.Wedge.Spin.Deferred.Nested.Cut
open scoped Classical
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {n N H a b p : ℕ}
  {Γ : V → Upper (Fin n)} {c d : Upper (Fin n)}
  {gate gate₁ : Set (Fin n) → Prop} {Λ Δ Ξ J L U : Set (Fin n)}
  {χ ψ : Fin n → Bool}

/-- A support is acceptable if it contains no whole frozen component
and its visible part satisfies the previous test. -/
def sweepGate (Γ : V → Upper (Fin n)) (U : Set (Fin n))
    (gate : Set (Fin n) → Prop) (L : Set (Fin n)) :=
  Below Γ L ∧ ∀ J ⊆ L, Disjoint J U → gate J

theorem sweepGate_down (h : J ⊆ L) (e : sweepGate Γ U gate L) :
    sweepGate Γ U gate J :=
  ⟨fun g q => e.1 g (q.trans h),fun z v => e.2 z (v.trans h)⟩

theorem sweepGate_guard (x : ∀ i, i ∈ U ↔ ∃ g, i ∈ (Γ g).zone)
    (a : Disjoint Λ U) (b : Δ ⊆ U) :
    Guards Γ gate (sweepGate Γ U gate) Λ Δ (Λ ∪ Δ) := by
  refine ⟨fun _ e => e.1,?_,?_⟩
  · intro L h m
    have t (i) (q : i ∈ L) : i ∉ U := by
      intro v
      obtain ⟨j,w⟩ := (x _).mp v
      exact m i q j w
    exact ⟨h.2 L (Set.Subset.refl _) (Set.disjoint_left.mpr fun i q => t i q),
      fun i q => ⟨.inl,fun v => v.resolve_right (fun y => t i q (b y))⟩⟩
  intro g L sub _ i w
  exact ⟨.inr,fun v => v.resolve_left (fun y =>
    Set.disjoint_left.mp a y ((x _).mpr ⟨g,sub w⟩))⟩

theorem mass_restrict (h : J ⊆ L) (e : ∀ i ∈ J, χ i = ψ i) :
    Cut.mass (Slice.sort N H a) χ J ≤ Cut.mass (Slice.sort N H b) ψ L := by
  unfold Cut.mass
  refine sum_le_sum (fun i _ => ?_)
  by_cases q : i ∈ J
  · rw [ite_eq_left q,ite_eq_left (h q),e i q]
    exact le_rfl
  rw [ite_eq_right q]
  exact Nat.zero_le _

theorem sweepGate_skip (h : a ≤ b)
    (v : ∀ J, Pinnacle.skip N H b χ c J → gate J)
    (same : ∀ i ∉ c.hidden, ψ i = χ i)
    (large : ∀ g, Disjoint (Γ g).zone d.hidden →
      N*a < Cut.mass (Slice.sort N H a) ψ (Γ g).zone)
    (q : Pinnacle.skip N H a ψ d L) :
    sweepGate Γ c.hidden gate L ∧ Disjoint L d.hidden := by
  refine ⟨⟨?_,?_⟩,q.2⟩
  · intro g u
    exact (large _ (q.2.mono_left u)).not_ge
      ((mass_restrict u (fun _ _ => rfl)).trans q.1)
  intro J t w
  exact v J ⟨(mass_restrict t (fun i b =>
    (same i (Set.disjoint_left.mp w b)).symm)).trans
      (q.1.trans (Nat.mul_le_mul_left _ h)),w⟩

end NR53.Wedge.Spin.Deferred.Nested
end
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

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil
variable {gate₀ : Set (Fin n) → Prop}
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
include ans

theorem Shown.cold_mass (w : Bands.colors n f.lit = f.bits)
    (u : I) (N H b : ℕ) :
    Cut.mass (Slice.sort N H b) f.bits (P₀.pieces u).zone ≤
      Cut.mass (Slice.sort N H b) z.bits (P₀.pieces u).zone + 2*N := by
  let k := base u + (skeleton P₀.pieces u).nodes
  have p : k ∈ Agenda.packet (skeleton P₀.pieces) base u :=
    Agenda.mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩
  have v := ans.colors.below p
  have e₀ : Old.area n f.chart k = (P₀.pieces u).zone := by
    rw [P₀.data.zone]
    exact Set.ext (fun i => ans.colors.maps.tail u i)
  change Old.area n (dossier n g.z f.z log stub mask).tape k = (P₀.pieces u).zone at e₀
  have l := v.symm.mass_le (Slice.sort N H b)
  rw [← v.area,e₀] at l
  rw [← w]
  exact l

theorem Shown.old_hue (i : Fin n) (h : i ∉ g.shape.hidden) : z.bits i = g.bits i := by
  have t : i ∉ Y := fun p => h (ans.colors.source _ ((ans.sizes i).mp p))
  have e := congrFun ans.col i
  simp only [twist,t,ite_false,Ledger.blend,h] at e
  cases q : z.bits i <;> cases r : g.bits i <;> simp [signs,q,r] at e ⊢ <;> omega

theorem Shown.lower_hidden : z.shape.hidden ⊆ g.shape.hidden :=
  ans.covered.below P₀.data.zone ans.colors.maps.sync

theorem Shown.sweep (w : Bands.colors n f.lit = f.bits)
    (old : Covers P₀.pieces f.shape)
    (huge : ∀ u, Disjoint (P₀.pieces u).zone f.shape.hidden →
      N*(a+2) < Cut.mass (Slice.sort N H (a+2)) f.bits (P₀.pieces u).zone)
    (r : a ≤ b)
    (past : ∀ L, Pinnacle.skip N H b g.bits g.shape L → gate₀ L) :
    ∀ L, Pinnacle.skip N H a z.bits z.shape L →
      sweepGate P₀.pieces g.shape.hidden gate₀ L ∧ Disjoint L z.shape.hidden := by
  have large (u : I) (t : Disjoint (P₀.pieces u).zone z.shape.hidden) :
      N*a < Cut.mass (Slice.sort N H a) z.bits (P₀.pieces u).zone := by
    rw [ans.covered.hidden old] at t
    have q : N*(a+2) < Cut.mass (Slice.sort N H a) f.bits (P₀.pieces u).zone := huge u t
    have v := ans.cold_mass w u N H a
    rw [Nat.mul_add,Nat.mul_comm N 2] at q
    omega
  exact fun _ h => sweepGate_skip r past ans.old_hue large h

theorem Shown.gate_open
    (past : ∀ L, Pinnacle.skip N H b g.bits g.shape L → gate₀ L)
    {L : Set (Fin n)}
    (m : earlier N H b g.bits z.bits g.shape L) :
    sweepGate P₀.pieces g.shape.hidden gate₀ L ∧ Disjoint L z.shape.hidden := by
  refine ⟨⟨?_,fun _ e _ => past _ (skip_lower e m.1)⟩,m.1.2.mono_right ans.lower_hidden⟩
  intro u h
  rw [P₀.data.zone] at h
  exact Set.disjoint_left.mp m.1.2 (h (P₀.base.mem u))
    ((ans.colors.maps.sync.hidden _).mpr ⟨u,P₀.base.mem u⟩)

end NR15.Root.Cargo
