import NR15.Flag.MZTrace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open Wedge.Spin.Crop

def shift (e : Fin n ≃ Fin n) (task : Reprice.Task (Ordinary.Name p S₀) n) :
    Reprice.Task (Ordinary.Name p S₀) n :=
  ⟨task.place.trans e.symm,task.toll,task.even,task.viable⟩

def turn (e : Fin n ≃ Fin n) (f : Fin n → Fin n) : Fin n → Fin n := fun i => e.symm (f (e i))

theorem pairs {α β : Spin.Structure (Fin n)} (g : Frame e.toEmbedding α β)
    (u : α.Pairs (Nested.mates (Branched.layout task))) :
    β.Pairs (Nested.mates (Branched.layout (shift e task))) := by
  induction g with
  | void => trivial
  | pair i j =>
    obtain ⟨k,b,a,c⟩ := u
    exact ⟨k,b,(e.eq_symm_apply).mpr a,(e.eq_symm_apply).mpr c⟩
  | merge _ _ a b => exact ⟨a u.1,b u.2⟩
  | raise _ _ a => exact a u

theorem space (g : UpperFrame e.toEmbedding c ξ) (v : Space (Branched.layout task) c) :
    Space (Branched.layout (shift e task)) ξ := by
  refine ⟨Set.ext ?_,pairs g.full v.pairs⟩
  intro i
  have b : i ∈ ξ.zone ↔ e i ∈ c.zone := g.full.mem
  rw [b,v.cover]
  exact exists_congr fun k => (e.symm_apply_eq).symm

theorem dummy (e : Fin n ≃ Fin n) (task : Reprice.Task (Ordinary.Name p S₀) n) (i : Fin n) :
    dummyRow (shift e task) i ↔ dummyRow task (e i) :=
  exists_congr fun j => e.eq_symm_apply

def labels (n : ℕ) (l r a : Mem ℕ) := tab 0 n fun i => r (a (l i))

def address (n r : ℕ) (l w : Mem ℕ) (u : Addr) : Addr :=
  (tab 0 n (fun i => w (u.1 i)),labels n l w u.2.1,tab 0 r fun j => w (u.2.2 j))

def sign (n : ℕ) (l : Mem ℕ) (h : Mem F) : Mem F := tab 0 n fun i => h (l i)
def badge (n : ℕ) (l : Mem ℕ) (h : Mem Bool) : Mem Bool := tab false n fun i => h (l i)

structure Code (e : Fin n ≃ Fin n) (l w : Mem ℕ) : Prop where
  direct : ∀ i : Fin n, l i.val = (e i).val
  back : ∀ i : Fin n, w i.val = (e.symm i).val

namespace Code
variable {l₁ w : Mem ℕ} (v : Code e l₁ w)
include v

theorem labels_eq (a : Mem ℕ) (i : Fin n) : labels n l₁ w a i.val = w (a (e i).val) := by
  unfold labels
  rw [tab_in _ _ i.isLt,v.direct]

theorem names (m : p ≤ n) (s₁ : Names (Branched.layout task) u) :
    Names (Branched.layout (shift e task)) (address n r l₁ w u) := by
  have t (i : Fin p) : (address n r l₁ w u).1 i.val = (e.symm ((Branched.layout task).leg (i,false))).val := by
    unfold address
    dsimp only
    rw [tab_in _ _ (i.isLt.trans_le m),s₁.tip,v.back]
  refine ⟨t,?_,?_⟩
  · intro i
    rw [t]
    change labels n l₁ w u.2.1 _ = _
    rw [v.labels_eq,Equiv.apply_symm_apply,←s₁.tip,s₁.other,v.back]
    rfl
  · intro j
    unfold address
    dsimp only
    rw [tab_in _ _ j.val.isLt,s₁.one,v.back]
    rfl

theorem access (g : UpperFrame e.toEmbedding c ξ) (m : p ≤ n)
    (v₀ : Access c u h a task π τ χ A) :
    Access ξ (address n r l₁ w u) (sign n l₁ h) (labels n l₁ w a)
      (shift e task) (π ∘ e) (τ ∘ e) (χ ∘ e) (A.pull (incl F e.toEmbedding)) := by
  refine ⟨space g v₀.space,fun i t => v₀.outside _ (mt g.full.mem.mpr t),
    ?_,fun i d => v₀.zero _ ((dummy _ _ _).mp d),?_,?_,?_,?_,v.names m v₀.names⟩
  · intro i d j
    exact (at_entry e.toEmbedding A i j).trans (v₀.silent _ ((dummy _ _ _).mp d) _)
  · intro j
    change τ (e (e.symm (Units task j))) % 2 = 0
    rw [Equiv.apply_symm_apply,v₀.even]
  · intro j
    change χ (e (e.symm (gate task j))) = false
    rw [Equiv.apply_symm_apply,v₀.clear]
  · intro i
    rw [v.labels_eq,v₀.initial,v.back]
    rfl
  · intro i
    unfold sign
    rw [tab_in _ _ i.isLt,v.direct,v₀.marks]
    exact if_congr (dummy _ _ _).symm rfl rfl
end Code
end NR15.Flag.Macro.Migrate
