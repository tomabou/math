import NR53.InitLabPeriodAtBase
import NR53.InitLabPeriodVirtual
import NR53.AxisTree
import NR53.InitLabPeriodWalkData
import NR53.InitLabPeriodAnchorTier
import NR53.InitLabPeriodStatusView

/-! The marker leaves the physical map unchanged, including the column directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical
open Phys.Reader
variable {p s π : Fin n → ℤ} {L K : Set (Fin n)} {γ : Fin n → Bool}
  {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u w : Fin n → Pile F} {c : Fin n}
  {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {v : Fin n → Fin n → F}
namespace Bound

theorem tree_marker (a : j ∈ L) (pair : ∀ i, i ∈ L ↔ root i = root j)
    (z : ∀ i ∈ L, ∀ k ∈ L, C i k = 0) (e : ∀ i ∈ L, v i = axis F i) (t : ℕ) :
    Phys.Tree C root (fun i => virtualPile F i.val j.val t) j L v := by
  let r := virtualPlate F L 0 0 j
  have y : centers r.pin L = {j} := virtual_centers a
  have b : r.cell j = L := virtual_cell a
  refine .node (v:=fun i => axis F i) a ?_ ?_ (virtual_points F L 0 0 j t) ?_ ?_ ?_
  · intro i h
    rw [show centers (virtualPlate F L 0 0 j).pin L = {j} from y,Set.mem_singleton_iff]
    exact ite_eq_left h
  · intro k h
    rw [virtual_centers a,Set.mem_singleton_iff] at h
    subst k
    exact b.le
  · intro k h
    rw [virtual_centers a,Set.mem_singleton_iff] at h
    subst k
    rw [virtual_cell a]
    exact .leaf a pair (fun _ _ => rfl) z (fun _ _ => rfl)
  · intro i h k g d
    exact (d (by simp [virtualPlate,h,g])).elim
  intro i h
  rw [e i h,Plate.axis_at]
  simp [virtualPlate]

theorem anchor_tree (a : Phys.Tree C root u j L v) (q : AtBase mask ρ len u j L) :
    Phys.Tree C root (adjusted n mask ρ len u) j L v := by
  induction a with
  | @leaf u j L v h pair z blank entry =>
    by_cases t : mask j.val = true
    · refine (tree_marker h pair blank entry (len j.val)).change ?_ (fun _ _ => rfl)
      intro i m
      rw [q.ghost m (z _ m) t]
      exact .inr (.refl _)
    exact .leaf h pair (fun _ m => by rw [q.real m (z _ m) t];exact z _ m) blank entry
  | @node u j L v w B h child sub pt _ cross entry ih =>
    exact .node (d:=reposition B mask ρ len) (v:=w) h child sub (shifted_points pt)
      (fun _ m => ih _ m (q.down pt (sub _ m))) cross entry

end Bound
end

/-! Both the numerical and physical readings see exactly the same rooted leaf. -/
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
namespace Bound

theorem initial_key (x : Refill.File F) (i o : ℕ) :
    savedName (x.cell i o).2.2 (x.cell i o).1 0 = x.root i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    change savedName (x.write i o (x.cell i o)).2.2 (x.write i o (x.cell i o)).1 0 = _
    simp only [File.write]
    split
    · rw [push_name _ _ _ _ _ _ _ (Nat.zero_le _)]
      exact ih
    exact ih

theorem leaf_origin (t : Tops x E root π p o α B P f G) (m : j ∈ centers f α.zone) :
    ∀ i ∈ Reader.part f j, x.root i.val = savedName (x.pile n o i) j.val 0 := by
  intro i y
  rw [← ((t.part _ m).live _ y).head]
  exact (initial_key _ _ _).symm

structure Marking (x : Refill.File F) (n : ℕ) (mask : Mem Bool) (len : Mem ℕ) : Prop where
  uniform : ∀ i : Fin n, mask i.val = mask (x.root i.val)
  rate : ∀ i : Fin n, mask i.val = true → len i.val = len (x.root i.val)
  positive : ∀ i : Fin n, mask i.val = true → 0 < len i.val

theorem Marking.bottom (w : Marking x n mask len)
    (t : Tops x E root π p o α B P f G) (m : j ∈ centers f α.zone) :
    AtBase mask x.root len (x.pile n o) j (Reader.part f j) :=
  ⟨leaf_origin t m,fun _ _ => w.uniform _,fun _ _ => w.rate _,fun _ _ => w.positive _⟩

end Bound
end

end NR53.Branched.Rescan.Period
