import NR53.TieLabSpliceOffset
import NR53.TieLabWindow

/-! The top pieces partition both occupied axes and the postorder record interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]

def SeparateTops : Spin.Structure (Fin n) → Prop
  | .merge α β => Disjoint α.zone β.zone ∧ SeparateTops α ∧ SeparateTops β
  | _ => True

theorem separate_tops (u : Spin.Built r₀ α π P σ Y A) : SeparateTops α := by
  induction u with
  | void | pair | raise => trivial
  | merge _ _ d x y => exact ⟨d,x,y⟩
  | adjust _ _ _ h => exact h

theorem root_at (u : c ≤ o) (b : o < c+α.nodes) :
    ∃ γ d, Root α c γ d ∧ d ≤ o ∧ o < d+γ.nodes := by
  induction α generalizing c with
  | void | pair => simp only [Spin.Structure.nodes] at b;omega
  | stretchBy => exact ⟨_,_,.stem,u,b⟩
  | merge α β h g =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at b
    by_cases t : o < c+α.nodes
    · obtain ⟨γ,d,w,z,m⟩ := h u t
      exact ⟨γ,d,.left w,z,m⟩
    obtain ⟨γ,d,w,z,m⟩ := g (le_of_not_gt t) b
    exact ⟨γ,d,.right w,z,m⟩

/-! The owner key identifies the exact top component and all its coordinates. -/
section

def Tags (α : Spin.Structure (Fin n)) (heads : Mem ℕ) :=
  ∀ x ∈ α.zone, ∀ z, α.together x z ↔ heads x.val = heads z.val

namespace Root
variable (h : Root α c γ b) (u : SeparateTops α)
include h u

theorem reaches (v : x ∈ γ.zone) (t : α.together x z) : z ∈ γ.zone := by
  induction h with
  | pair | stem => exact t.2
  | @left α β _ _ _ g ih =>
    rcases (show α.together x z ∨ β.together x z from t) with k|k
    · exact ih u.2.1 v k
    exact (Set.disjoint_left.mp u.1 (g.sub v) (Spin.Structure.member k).1).elim
  | @right α β _ _ _ g ih =>
    rcases (show α.together x z ∨ β.together x z from t) with k|k
    · exact (Set.disjoint_left.mp u.1 (Spin.Structure.member k).1 (g.sub v)).elim
    exact ih u.2.2 v k

theorem unique_axis (g : Root α c ω d) (v : x ∈ γ.zone) (t : x ∈ ω.zone) :
    γ = ω ∧ b = d := by
  induction h generalizing ω d with
  | pair | stem => cases g;exact ⟨rfl,rfl⟩
  | left r ih =>
    cases g with
    | left j => exact ih u.2.1 j v t
    | right j => exact (Set.disjoint_left.mp u.1 (r.sub v) (j.sub t)).elim
  | right r ih =>
    cases g with
    | left j => exact (Set.disjoint_left.mp u.1 (j.sub t) (r.sub v)).elim
    | right j => exact ih u.2.2 j v t

theorem class_at (v : x ∈ γ.zone) (m : Tags α heads) (z : Fin n) :
    z ∈ γ.zone ↔ heads x.val = heads z.val := by
  rw [← m _ (h.sub v)]
  exact ⟨h.one _ v z,h.reaches u v⟩

end Root

end

/-! Every record belonging to a top piece has a pivot in that piece. -/
theorem Root.tape (g : Root α c γ b) (u : Kept (orderTag n κ).Known r₀ c α π P σ Y A) :
    ∃ T B, Kept (orderTag n κ).Known r₀ b γ π P σ T B := by
  induction u with
  | void => cases g
  | pair i j k => cases g; exact ⟨_,_,.pair i j k⟩
  | raise y i j k m l x r s a h =>
    cases g;exact ⟨_,_,.raise y i j k m l x r s a h⟩
  | merge _ _ _ i j =>
    cases g with
    | left h => exact i h
    | right h => exact j h
  | adjust _ o f t =>
    obtain ⟨T,B,w⟩ := t g
    exact ⟨T,B,.adjust w o (fun _ m => f _ (g.sub m))⟩

theorem Root.pin (g : Root α c γ b) (u : Kept (orderTag n y.tape).Known r₀ c α π P σ Y A)
    (l : b ≤ o) (h : o < b+γ.nodes) :
    ∃ x ∈ γ.zone, Fast.peak y o = x.val := by
  obtain ⟨_,_,q⟩ := g.tape u
  obtain ⟨x,z,v,_⟩ := q.taped.colors l h
  exact ⟨_,z,v⟩

/-! A labeled directory separates all roots, including isolated pairs with no records. -/
structure Tagged (n : ℕ) (α : Spin.Structure (Fin n)) (heads : Mem ℕ)
    (y : Refill.File F) (vr : Fast.Ranges) : Prop where
  full : Fast.Good y vr
  size : y.count = α.nodes
  apart : SeparateTops α
  tags : Tags α heads
  pin : ∀ ⦃γ b⦄, Root α 0 γ b → ∀ ⦃o⦄, b ≤ o → o < b+γ.nodes →
    ∃ x ∈ γ.zone, Fast.peak y o = x.val

theorem tagged (g : Tags α heads) (v : Fast.Good y vr)
    (u : Kept (orderTag n y.tape).Known r₀ 0 α π P σ Y A) (l : y.count = α.nodes) :
    Tagged n α heads y vr :=
  ⟨v,l,separate_tops u.taped.built,g,fun _ _ h _ => h.pin u⟩

def atRow (heads : Mem ℕ) (y : Refill.File F) (o : ℕ) := heads (Fast.peak y o)

theorem Tagged.row (t : Tagged n α heads y vr) (v : o < y.count) :
    ∃ γ b, Root α 0 γ b ∧ b ≤ o ∧ o < b+γ.nodes := by
  rw [t.size,← Nat.zero_add α.nodes] at v
  exact root_at (Nat.zero_le _) v

theorem Tagged.pivot (t : Tagged n α heads y vr) (v : o < y.count) :
    Fast.peak y o < n := by
  obtain ⟨_,_,q,u,w⟩ := t.row v
  obtain ⟨i,_,f⟩ := t.pin q u w
  exact f.trans_lt i.isLt

theorem Tagged.belongs (t : Tagged n α heads y vr) (g : Root α 0 γ b)
    (u : x ∈ γ.zone) (v : o < y.count) :
    atRow heads y o = heads x.val ↔ b ≤ o ∧ o < b+γ.nodes := by
  constructor
  · intro a
    obtain ⟨ω,d,w,h,z⟩ := t.row v
    obtain ⟨i,l,j⟩ := t.pin w h z
    rw [atRow,j] at a
    obtain ⟨rfl,rfl⟩ := g.unique_axis t.apart w u
      ((w.class_at t.apart l t.tags x).mpr a)
    exact ⟨h,z⟩
  rintro ⟨h,z⟩
  obtain ⟨i,l,j⟩ := t.pin g h z
  rw [atRow,j]
  exact (g.class_at t.apart l t.tags x).mp u

/-! No repeated-pivot block crosses the endpoint of a top component. -/
def blockKey (heads : Mem ℕ) (y : Refill.File F) (vr : Fast.Ranges) (k : ℕ) :=
  atRow heads y (Runs.tip vr.1 k)

def begins (heads : Mem ℕ) (y : Refill.File F) (vr : Fast.Ranges) (k : ℕ) :=
  decide (k = 0) || !decide (blockKey heads y vr (k-1) = blockKey heads y vr k)

def blockCount (heads : Mem ℕ) (y : Refill.File F) (vr : Fast.Ranges) (k : ℕ) :=
  (enumerate (fun j => decide (blockKey heads y vr j = blockKey heads y vr k)) vr.1.1).1

theorem boundary (v : Fast.Good y vr) (a : o ≤ y.count) (heads : Mem ℕ)
    (h : 0 < o → o < y.count → atRow heads y (o-1) ≠ atRow heads y o) :
    cut vr.1 (Fast.zone vr.1 o) = o := by
  rcases a.eq_or_lt with rfl|a
  · rw [← v.partition.last,Splice.zone_cut v.partition le_rfl]
  obtain ⟨b,l,t⟩ := v.zone_valid a
  refine le_antisymm l (le_of_not_gt ?_)
  intro m
  have d := v.partition.same _ b (o-1) (Nat.le_sub_one_of_lt m)
    ((Nat.sub_le _ 1).trans_lt t)
  have e := v.partition.same _ b _ l t
  exact h (by omega) a (congrArg heads (d.trans e.symm))

structure Segment (vr : Fast.Ranges) (γ : Spin.Structure (Fin n)) (b j l : ℕ) : Prop where
  pos : 0 < l
  room : j+l ≤ vr.1.1
  first : cut vr.1 j = b
  last : cut vr.1 (j+l) = b+γ.nodes

theorem Tagged.segment (v : Tagged n α heads y vr) (u : Root α 0 γ b)
    (h : 0 < γ.nodes) : ∃ j l, Segment vr γ b j l := by
  obtain ⟨x,t,_⟩ := v.pin u (Nat.le_refl b) (Nat.lt_add_of_pos_right h)
  have e : b+γ.nodes ≤ y.count := by rw [v.size];simpa using u.limits.2
  have w : b < y.count := (Nat.lt_add_of_pos_right h).trans_le e
  have a : cut vr.1 (Fast.zone vr.1 b) = b := by
    apply boundary v.full w.le heads
    intro r f k
    have z := (v.belongs u t f).mpr ⟨le_rfl,Nat.lt_add_of_pos_right h⟩
    have g := ((v.belongs u t ((Nat.sub_le _ 1).trans_lt f)).mp (k.trans z)).1
    omega
  have d : cut vr.1 (Fast.zone vr.1 (b+γ.nodes)) = b+γ.nodes := by
    apply boundary v.full e heads
    intro r f k
    have z := (v.belongs u t ((Nat.sub_le _ 1).trans_lt f)).mpr ⟨by omega,by omega⟩
    have g := ((v.belongs u t f).mp (k.symm.trans z)).2
    omega
  have p : Fast.zone vr.1 b < Fast.zone vr.1 (b+γ.nodes) := by
    by_contra! z
    have g := v.full.partition.mono z (Fast.zone_spec _ _).1
    rw [a,d] at g
    omega
  obtain ⟨l,q⟩ := Nat.exists_eq_add_of_le p.le
  refine ⟨_,l,?_,?_,a,?_⟩
  · omega
  · rw [← q]
    exact (Fast.zone_spec _ _).1
  rw [← q];exact d

/-! The numerical label of a block is constant exactly on the interval of its top component. -/
namespace Segment
variable (v : Segment vr γ b j l)

include v

theorem left : j < vr.1.1 := (Nat.lt_add_of_pos_right v.pos).trans_le v.room

theorem nodes (g : Fast.Good y vr) : 0 < γ.nodes := by
  have r := g.partition.step _ v.left
  have z := g.partition.mono (show j+1 ≤ j+l by have := v.pos;omega) v.room
  rw [v.first] at r
  rw [v.last] at z
  omega

theorem pages (g : Fast.Good y vr) (r : k < vr.1.1) :
    (b ≤ Runs.tip vr.1 k ∧ Runs.tip vr.1 k < b+γ.nodes) ↔ j ≤ k ∧ k < j+l := by
  rw [← v.last,← v.first]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨le_of_not_gt fun h => a.not_gt (g.partition.ordered h v.left),
      lt_of_not_ge fun h => e.not_ge ((g.partition.mono h r.le).trans (g.partition.lower r))⟩
  rintro ⟨a,e⟩
  exact ⟨(g.partition.mono a r.le).trans (g.partition.lower r),
    (g.partition.next r).trans_le (g.partition.mono e v.room)⟩

theorem slice (g : Fast.Good y vr) (h : k < l) :
    b ≤ Runs.tip vr.1 (j+k) ∧ Runs.tip vr.1 (j+k) < b+γ.nodes :=
  (v.pages g ((Nat.add_lt_add_left h _).trans_le v.room)).mpr
    ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h _⟩

variable (t : Tagged n α heads y vr) (u : Root α 0 γ b)
include t u

theorem key_at (x : Fin n) (s : x ∈ γ.zone) (r : k < vr.1.1) :
    blockKey heads y vr k = heads x.val ↔ j ≤ k ∧ k < j+l :=
  (t.belongs u s (t.full.partition.room r)).trans (v.pages t.full r)

theorem class_of (x : Fin n) :
    x ∈ γ.zone ↔ blockKey heads y vr j = heads x.val := by
  obtain ⟨i,d,_⟩ := t.pin u (Nat.le_refl b) (Nat.lt_add_of_pos_right (v.nodes t.full))
  have y := (v.key_at t u i d v.left).mpr ⟨le_rfl,Nat.lt_add_of_pos_right v.pos⟩
  rw [y]
  exact u.class_at t.apart d t.tags x

theorem belongs_iff (r : k < vr.1.1) :
    blockKey heads y vr k = blockKey heads y vr j ↔ j ≤ k ∧ k < j+l := by
  obtain ⟨x,d,_⟩ := t.pin u (Nat.le_refl b) (Nat.lt_add_of_pos_right (v.nodes t.full))
  rw [(v.class_of t u x).mp d]
  exact v.key_at t u x d r

end Segment

end NR53.Repair.Actual.Forest
