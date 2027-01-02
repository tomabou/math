import NR53.FilePlanData

/-! The same relocation is applied to any subset of live leaves, with a separate bit for the inserted leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}

def marked (B : Board) (a : ℕ) := decide (0 < size (B 0 a))
def payload (P : Plan) (M : Board) (bit : Bool) (j : ℕ) :=
  if j = P.length then bit else marked M (P.origin j)
def cleared (P : Plan) (M : Board) :=
  scan M (fun j B => update P.capacity B (P.origin j) 0)
def paint (P : Plan) (M : Board) (bit : Bool) (j : ℕ) (B : Board) :=
  if payload P M bit j then update P.capacity B (P.slot j) 1 else B
def transport (P : Plan) (M : Board) (bit : Bool) :=
  scan (cleared P M P.length) (paint P M bit) (P.length+1)
def repaint (S : Finset ℕ) (a h : ℕ) (T : Finset ℕ) (bit : Bool) :=
  if bit then insert (fresh S a h) (T.image (move S a h)) else T.image (move S a h)

theorem Registers.marked (m : Registers H T M) (a : ℕ) :
    OrderTree.marked M a = true ↔ a ∈ T := by
  rw [OrderTree.marked,decide_eq_true_eq,m.counts 0 (Nat.zero_le _),card_pos]
  simp [block,Finset.Nonempty]

theorem Plan.Valid.source_small (d : P.Valid H S a h) (m : j < P.length) :
    P.origin j < 2^H := by
  have e := (mem_block.mp (d.old_mem m)).2
  obtain ⟨_,_,v,w,_⟩ := d
  have z := (parent_idx w.bound e).trans (above_root v le_rfl)
  simpa [base] using (idx_iff.mp z).2

theorem Plan.Valid.erased (d : P.Valid H S a h) (u : Registers H T M) (l : k ≤ P.length) :
    Registers H (T \ (range k).image P.origin) (cleared P M k) := by
  induction k with
  | zero => simpa [cleared,scan] using u
  | succ k ih =>
    have q := (ih (by omega)).disable (d.source_small l)
    have e : T \ insert (P.origin k) ((range k).image P.origin) =
        (T \ (range k).image P.origin).erase (P.origin k) := by
      ext; simp only [mem_sdiff,mem_insert,mem_erase];tauto
    rw [show cleared P M (k+1) = update P.capacity (cleared P M k) (P.origin k) 0 from rfl,
      d.cap,range_add_one,image_insert,e]
    exact q

/-! The mask is cleared using the old address list. It is then filled from the original, immutable handle, even when old and new slots overlap. -/
def targets (P : Plan) (M : Board) (bit : Bool) (k : ℕ) :=
  ((range k).filter fun j => payload P M bit j).image P.slot

theorem targets_next (P : Plan) (M : Board) (bit : Bool) (k : ℕ) :
    targets P M bit (k+1) =
      if payload P M bit k then insert (P.slot k) (targets P M bit k) else targets P M bit k := by
  rw [targets,range_add_one,filter_insert]
  split <;> simp_all [targets]

theorem Plan.Valid.filled (d : P.Valid H S a h) (u : Registers H T C)
    (M : Board) (bit : Bool) (l : k ≤ P.length+1) :
    Registers H (T ∪ targets P M bit k) (scan C (paint P M bit) k) := by
  induction k with
  | zero => simpa [targets,scan] using u
  | succ k ih =>
    have q := ih (by omega)
    rw [targets_next,scan,paint,d.cap]
    split
    · rw [union_insert]
      exact q.enable (d.slot_small (by omega))
    exact q

theorem Plan.Valid.transported (d : P.Valid H S a h) (u : Registers H T M)
    (bit : Bool) :
    Registers H ((T \ strip S a h) ∪ targets P M bit (P.length+1))
      (transport P M bit) := by
  have q := d.erased u le_rfl
  rw [d.origin_set] at q
  exact d.filled q M bit le_rfl

end NR53.OrderTree
