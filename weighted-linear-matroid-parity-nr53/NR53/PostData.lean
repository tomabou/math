import NR53.GroveRun
import NR53.RouteSpan
import NR53.RouteOld

/-! Two ordered column products and the intervening laminar odd tests. Inputs contain the original rows and old branch records only. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}

section

abbrev Job (F : Type) := Replace.Packet F × Mem ℤ × Mem Bool × Grid F

namespace Job
variable (x : Job F)
abbrev count := x.1.1
abbrev width := x.1.2.1.1
abbrev flags := x.1.2.1.2
abbrev price := x.2.1
abbrev changed := x.2.2.1
abbrev rows := x.2.2.2

def archive (e : I ≃ Fin x.width) : Archive F I := ⟨x.1,e⟩

def shape : Grove :=
  ((x.count,x.width),tab 0 x.count (fun i => (x.flags i).1),
    tab (fun _ => false) x.count (fun i => (x.flags i).2.2.2.2),x.changed)

def previous := (Replace.solve true x.1).2.2

def active (o i : ℕ) := x.changed i && (x.flags o).2.2.2.2 i

def spent (o : ℕ) := scan (0:ℤ) (fun i s =>
    s + if x.active o i then x.price i else 0) x.width

def actions := tab (((fun _ => false),0,0) : Replace.Adaptive.Action) x.count
  (fun o => ((x.flags o).2.2.2.2,(x.flags o).2.2.1 - x.spent o,(x.flags o).2.2.2.1))

def signed := tab (0:ℤ) x.width (fun i => if x.changed i then 0 - x.price i else x.price i)

def table := x.shape.answers x.rows x.previous

def vectors := rectangle x.count x.width (fun o i =>
  if (x.flags o).2.2.2.2 i then x.table o i else 0)

def rankInput : Heavy.Input := ((x.count,x.width),x.shape.2.2.1)

def bids : Grid ℤ := (Heavy.run x.rankInput).2.2

def arg : Replace.Adaptive.Input F :=
  ((x.count,x.width,x.actions,x.bids),(x.signed,fun _ => false),x.vectors)

def bare : Replace.Adaptive.Answer F Replace.Adaptive.Guides :=
  (((fun _ => (0,fun _ => 0)),(fun _ _ => 0),fun _ _ => 0),x.signed,fun _ => false)

def solve := if x.count = 0 then x.bare else Replace.Adaptive.solve x.arg

theorem success : Replace.Adaptive.Success x.arg x.solve := by
  rw [solve]
  split
  · rename_i h
    refine ⟨fun i u => ?_,?_⟩
    · change i < x.count at u
      omega
    · change x.bare.2 = Replace.Adaptive.guides x.arg x.count
      rw [h]
      rfl
  · exact Replace.Adaptive.success _

def session (e : I ≃ Fin x.width) : Session F I :=
  ⟨x.arg,e,x.solve,x.success⟩

end Job

end

/-! Proof that the laminar solver sees the actual branch masks. Only real leaf coordinates are reversed in these tests. -/
section
variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

section

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
theorem in_mask (u : o < x.count) (e : I ≃ Fin x.width) (i : I) :
    (e i).val ∈ x.shape.area o ↔ (x.archive e).zone o i := by
  rw [Grove.area,mem_filter,and_iff_right (show (e i).val ∈ range x.shape.width from mem_range.mpr (e i).isLt)]
  change tab (fun _ => false) x.count (fun i => (x.flags i).2.2.2.2) o (e i).val = true ↔ _
  rw [tab_in _ _ u]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq F] [Field F] in
theorem lift_index {a : ℕ} (e : I ≃ Fin x.width) (h : a ∈ x.shape.area o) :
    ∃ i, a = (e i).val := by
  have b : a < x.width := mem_range.mp (mem_filter.mp h).1
  exact ⟨e.symm ⟨a,b⟩,by simp⟩

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
theorem sound {L : Set I} (m : (x.archive e).Span 0 x.count L) : x.shape.Sound := by
  constructor
  · intro o u
    obtain ⟨i,h,v⟩ := m.active o (Nat.zero_le _) u
    have d : x.shape.pin o = (e i).val :=
      (tab_in 0 (fun i => (x.flags i).1) u).trans h
    rw [d]
    exact (in_mask u e i).mpr v
  · intro i j a b
    rcases m.nested i j (Nat.zero_le _) a b with k|k
    · left
      intro v d
      obtain ⟨y,rfl⟩ := lift_index e d
      exact (in_mask b e y).mpr (k _ ((in_mask (a.trans_lt b) e y).mp d))
    · right
      apply disjoint_left.mpr
      intro v d g
      obtain ⟨y,rfl⟩ := lift_index e d
      exact k _ ((in_mask (a.trans_lt b) e y).mp d) ((in_mask b e y).mp g)

structure Readable (x : Job F) (e : I ≃ Fin x.width) (π : I → ℤ)
    (Δ : Set I) (K : Form F (I → F)) : Prop where
  prices : ∀ i, x.price (e i).val = π i
  flip : ∀ i, x.changed (e i).val = true ↔ i ∈ Δ
  entries : ∀ i ∈ Δ, ∀ j, x.rows (e i).val (e j).val = physical K i j

namespace Readable
variable (d : Readable x e π Δ K)
include d

omit [Fintype I] [DecidableEq F] in
theorem active (m : Exactly Δ {i | (x.archive e).zone o i} Z) (i : I) :
    i ∈ Z ↔ x.active o (e i).val = true := by
  rw [m i,Job.active,Bool.and_eq_true,d.flip,and_comm]
  rfl

omit [Fintype I] [DecidableEq F] in
theorem selected (u : o < x.count) (m : Exactly Δ {i | (x.archive e).zone o i} Z) (i : I) :
    i ∈ Z ↔ (x.shape.chosen (e i).val && x.shape.mask o (e i).val) = true := by
  rw [d.active m i]
  change _ ↔ (x.changed (e i).val && tab (fun _ => false) x.count
    (fun i => (x.flags i).2.2.2.2) o (e i).val) = true
  rw [tab_in _ _ u]
  rfl

end Readable

end

/-! From the encoded leaf prices and contact rows to the exact inputs consumed by the second product. -/
namespace Readable
variable (d : Readable x e π Δ K)

include d

omit [DecidableEq F] in
theorem sum (n : Z.Nodup) (m : Exactly Δ {i | (x.archive e).zone o i} Z) :
    x.spent o = weight π Z := by
  let a := fun i => if x.active o i then x.price i else 0
  have p (k : ℕ) : scan (0:ℤ) (fun i s => s + a i) k = ∑ i ∈ range k, a i := by
    induction k with
    | zero => simp [scan]
    | succ k ih => rw [scan,ih,sum_range_succ]
  change scan (0:ℤ) (fun i s => s + a i) x.width = _
  rw [p,← Fin.sum_univ_eq_sum_range a,← Equiv.sum_comp e (fun i => a i.val),
    sum_weight _ _ n]
  have v : Z.toFinset = univ.filter (fun i => i ∈ Z) := by ext;simp
  rw [v,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [a,d.prices,d.active m]

omit [Fintype I] in
theorem initial (L : Set I) : (x.session e).Start Δ 0 L π := by
  intro i _
  change x.signed (e i).val = _
  rw [Job.signed,tab_in _ _ (e i).isLt,d.prices,zero_sub]
  by_cases v : i ∈ Δ
  · rw [ite_eq_left v,ite_eq_left ((d.flip i).mpr v)]
  · rw [ite_eq_right v,ite_eq_right (mt (d.flip i).mp v)]

theorem feed (g : x.shape.Sound) :
    (x.archive e).Feed Δ π K (x.session e) := by
  have act (o) (u : o < x.count) :
      x.actions o = ((x.flags o).2.2.2.2,(x.flags o).2.2.1 - x.spent o,(x.flags o).2.2.2.1) :=
    tab_in _ _ u
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro o u i
    change (x.actions o).1 (e i).val = true ↔ _
    rw [act o u]
    rfl
  · intro o u
    change (x.actions o).2.2 = _
    rw [act o u]
    rfl
  · intro o u Z n a
    change (x.actions o).2.1 = _
    rw [act o u,d.sum n a]
    rfl
  · intro o u Z _ a f h y k l
    change o < x.count at u
    let e' : I ≃ Fin x.shape.width := e
    have v₀ : ∀ j, x.previous o (e' j).val = f (axis F j) := h
    obtain ⟨z,b,n,v⟩ := g.response (e:=e') (f:=f) (A:=K) (C:=x.rows) (G:=x.previous)
      (i:=o) (X:=Z) u (d.selected u a) (fun i m => d.entries i ((a i).mp m).2) v₀ k l
    change ∀ j, x.shape.answers x.rows x.previous o (e j).val = raised K Z f z j at v
    refine ⟨z,b,n,fun i => ?_⟩
    change rectangle x.count x.width x.vectors o (e i).val = _
    rw [rectangle_in _ u (e i).isLt,Job.vectors,rectangle_in _ u (e i).isLt,
      Job.table,v i]
    rfl

end Readable

/-! Correctness of the combined postorder procedure for any valid exchange, including a singular restriction to the real axes alone. -/
section

structure Prepared (x : Job F) (e : I ≃ Fin x.width) (r : Bool)
    (α : Structure I) (π p s : I → ℤ) (P₀ : FamilyOut F I)
    (A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)) (A : Form F (I → F))
    (Z W : List I) : Prop where
  tape : Kept (x.archive e).Known r 0 α π p s P₀ A₀
  length : x.count = α.nodes
  readable : Readable x e π {i | i ∈ Z} (forestForm A A₀)
  odd : ∀ i, s i % 2 = 1
  same : α.uniform s
  legal : Legal p s A
  cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0
  closed : α.Closed Z
  unique : Z.Nodup
  leaves : ∀ i ∈ Z, i ∈ α.zone
  units : W.Nodup
  outside : ∀ i ∈ W, i ∉ α.zone
  tight : weight π Z + weight p W = 0
  reg : Regular (corner (physical (forestForm A A₀)) (Z++W))

namespace Prepared
variable (a : Prepared x e r α π p s P₀ A₀ A Z W)
include a

omit [DecidableEq F] in
theorem masks : x.shape.Sound := by
  have c := a.tape.taped.span
  rw [zero_add,← a.length] at c
  exact sound c

theorem known : Taped (ReadyAt (x.session e) {i | i ∈ Z}) r 0 α π p s P₀ A₀ :=
  a.tape.prepare a.cross (a.readable.feed a.masks)

theorem refit :
    ∃ K', Principal (Z++W) (physical (forestForm A A₀)) K' ∧
      Revision (x.session e) α π p s K' Z W :=
  a.known.refit a.odd a.same a.legal a.closed a.unique a.leaves a.units a.outside a.tight
    (fun i => ⟨fun h => ⟨a.leaves i h,h⟩,fun h => h.2⟩)
    (a.readable.initial _) a.reg

theorem revised {K' : Matrix I I F}
    (m : Principal (Z++W).reverse (physical (forestForm A A₀)) K') :
    Revision (x.session e) α π p s K' Z W := by
  obtain ⟨K,h,u⟩ := a.refit
  have eq := (h.reorder (Form.table_alt _ _) (append_outside a.leaves a.unique
    a.units a.outside) a.reg (List.reverse_perm _).symm).2.unique m
  rwa [← eq]

omit [DecidableEq F] in
theorem live : x.shape.live.card = Z.length := by
  let f := fun i => (e i).val
  have g : x.shape.live = Z.toFinset.image f := by
    ext i
    rw [Grove.live,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨b,c⟩
      obtain ⟨j,y⟩ := e.surjective ⟨i,b⟩
      have w : (e j).val = i := congrArg Fin.val y
      exact ⟨j,List.mem_toFinset.mpr ((a.readable.flip j).mp (by rw [w];exact c)),w⟩
    · rintro ⟨j,v,rfl⟩
      exact ⟨(e j).isLt,(a.readable.flip j).mpr (List.mem_toFinset.mp v)⟩
  rw [g,card_image_of_injective _ (fun _ _ d => e.injective (Fin.ext d)),
    List.toFinset_card_of_nodup a.unique]

end Prepared

end

end

end NR53.Postorder
