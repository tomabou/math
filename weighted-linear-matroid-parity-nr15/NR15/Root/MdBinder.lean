import NR15.Root.MdSupply
import NR15.Root.MdSignal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F



open Crop
open scoped Classical
variable {k : ℕ} {z : Mem ℕ} {s : Fin n → Bool} {b : Flip.Board F}
  {ι : Type*} {Λ : ι → ℝ}

abbrev Binder (F : Type) := Log F × ArchiveData F
abbrev LogStep (F : Type) := Binder F × Mem ℕ × Flip.Board F
local notation "emb" => (Function.Embedding.refl (Fin n))

namespace Binder

def desk (a : Binder F) (z : Mem ℕ) (b : Flip.Board F) : Desk F := ((a.1,z,b),a.2)

def order (x : LogStep F) : Ledger.Order F :=
  ((x.1.1,((x.1.1.route.1,0),x.1.1.route.2)),x.2)

def modify (x : LogStep F) : Binder F := ((order x).run,x.1.2)

def initial (u : Ledger.Stamp) (F : Type) [Field F] : Binder F :=
  ((Ledger.Stamp.paint u).issue F,Ledger.Stamp.stash F (Ledger.Stamp.tables u))

def item (d : Binder F) (i : ℕ) := Rescan.Period.Tables.owners d.2.2.2.2 i
def marked (d : Binder F) (i : ℕ) :=
  decide (item d i < d.1.route.1) && Rescan.Period.Tables.virtualMask d.2.2.2.2 (item d i)

structure Bound (d : Binder F) (B : Base V n) (D : V → Act F n) (k : ℕ) : Prop where
  log : Stored d.1 emb B D k
  owner : ∀ g, ∀ i ∈ B.area g, item d i.val = (B.axis g).val
  mask : ∀ i : Fin n, marked d i.val = true ↔ ∃ g, i ∈ B.area g

variable {d : Binder F}

theorem Bound.full (g : Closing (desk d z b) emb B D k s H) :
    Bound d B D k := ⟨g.stored,g.owned,g.applies⟩

theorem Bound.link (p : Bound d B D k) (h : Synced emb B D c ρ π (signs s))
    (o : ∀ i ∈ c.hidden, z i.val = (ρ i).val) (u : Flip.Encodes b (Spin.physical H) s) :
    Closing (desk d z b) emb B D k s H := by
  refine ⟨p.log,h.valid,?_,?_,fun _ _ _ => ⟨_,rfl⟩,u,p.owner,p.mask⟩
  · intro g i m
    obtain ⟨_,_,_,q⟩ := h.hit g
    change z i.val < n ∧ d.1.route.2.1 (z i.val) = _
    rw [o i ((h.hidden i).mpr ⟨g,m⟩),p.log.link.label]
    exact ⟨(ρ i).isLt,congrArg Fin.val (q.pin _ ((q.zone i).mp m))⟩
  intro g i m
  obtain ⟨_,_,_,q⟩ := h.hit g
  exact q.hue i ((q.zone i).mp m)

theorem Bound.assign (p : Bound d B D k) (z : Mem ℕ) (b : Flip.Board F) :
    Assign (order (d,z,b)).1.2 emb (fun _ => false) :=
  ⟨p.log.link.size,Nat.zero_le n,p.log.link.label,p.log.link.pos,fun _ => by simp [order]⟩

theorem Bound.more {b₀ : V → Fin n} (p : Bound d B D k)
    (q : Synced emb B (products emb B D b₀ H) c φ π χ)
    (o : ∀ i ∈ c.hidden, z i.val = (φ i).val) (u : Flip.Encodes b (Spin.physical H) s) :
    Bound (modify (d,z,b)) B (products emb B D b₀ H) (k+1) := by
  have t := Stored.offered (o:=order (d,z,b)) q p.log o u
  have w : Stored (modify (d,z,b)).1 emb B (products emb B D b₀ H) (k+1) :=
    Stored.renewed (o:=order (d,z,b)) p.log (p.assign _ _) t q.valid
  refine ⟨w,p.owner,fun i => ?_⟩
  unfold marked
  rw [w.link.size.trans p.log.link.size.symm]
  exact p.mask i

theorem Bound.changed (p : Bound d B D k) (a : Change emb B D D' H Y)
    (q : Synced emb B D' c φ π χ)
    (o : ∀ i ∈ c.hidden, z i.val = (φ i).val) (u : Flip.Encodes b (Spin.physical H) s) :
    Bound (modify (d,z,b)) B D' (k+1) := by
  rw [a.update] at q ⊢
  exact p.more q o u

theorem Bound.time (p : Bound d B D k) (z : Mem ℕ) (b : Flip.Board F) :
    ((order (d,z,b)).prior.route.1:ℝ) ≤ allowance n k ∧
    ((order (d,z,b)).1.2.1.1:ℝ) ≤ allowance n k ∧
    (order (d,z,b)).work ≤ allowance n k :=
  Stored.charges (o:=order (d,z,b)) p.log (p.assign z b)

theorem pay_modify (a : ι → LogStep F) (h : Budget Λ)
    (x : ∀ i, ((order (a i)).prior.route.1:ℝ) ≤ Λ i ∧
    ((order (a i)).1.2.1.1:ℝ) ≤ Λ i ∧ (order (a i)).work ≤ Λ i) :
    Paid F a (fun i => modify (a i)) Λ := by
  have y : Fixed F (@order F) := by circuit
  exact ((y.paid a h).seq (Ledger.paid_run _ h (fun i => (x i).1) (fun i => (x i).2.1)
    (fun i => (x i).2.2))).pair Paid.input.fst.snd

theorem pay_initial (a : ι → Ledger.Stamp) (h : Budget Λ)
    (p : ∀ i, ((a i).1.1:ℝ) ≤ Λ i) :
    Paid F a (fun i => initial (a i) F) Λ := by
  have w : Fixed F (fun _ : Ledger.Stamp => ((0,fun _ => false,fun _ _ => 0) : Flip.Board F)) := by circuit
  have b := (Paid.input.pair (w.paid a h)).seq (Ledger.Stamp.pay_start _ h p)
  exact b.fst.fst.pair b.snd

end Binder
end NR53.Wedge.Spin.Deferred.Nested
