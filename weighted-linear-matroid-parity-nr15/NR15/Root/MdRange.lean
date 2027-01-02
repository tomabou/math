import NR15.Root.MdSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L


/-- Numeric tests choose a contiguous interval in each pivot run. -/
structure Between (D : Postorder.Split.Table) (pick : ℕ → Prop) : Prop where
  convex : ∀ t < D.1, ∀ a b c, cut D t ≤ a → a ≤ b → b ≤ c → c < cut D (t+1) →
    pick a → pick c → pick b

abbrev Parts := ℕ × Postorder.Split.Table × Mem Bool

def runs (l : ℕ) (D : Postorder.Split.Table) (m : Mem Bool) (t : ℕ) :=
  enumerate (fun i => decide (cut D t ≤ i) && decide (i < cut D (t+1)) && m i) l

def pieces (l : ℕ) (D : Postorder.Split.Table) (m : Mem Bool) :=
  tab (0,(fun _ => (0:ℕ))) D.1 (runs l D m)

def held (d : Mem Ids) (t : ℕ) := decide (0 < (d t).1)

def groups (d : Mem Ids) (k : ℕ) :=
  let v := enumerate (held d) k
  (v.1,tab (0,0,0) v.1 fun i =>
    let j := v.2 i
    (j,(d j).2 0,(d j).2 ((d j).1-1)))

def intervals (l : ℕ) (D : Postorder.Split.Table) (m : Mem Bool) :=
  groups (pieces l D m) D.1

variable {d₀ : Mem Ids} {f : Mem ℕ}

structure Picked (l : ℕ) (D : Postorder.Split.Table) (pick : ℕ → Prop)
    (m : Mem Bool) : Prop extends Between D pick where
  bounded : ∀ t < D.1, cut D (t+1) ≤ l
  reads : ∀ t < l, m t = true ↔ pick t

theorem Raw.picked (r : Raw n χ κ D p₀) (b : Between D pick)
    (y : ∀ i < κ.1, m i = true ↔ pick i) : Picked κ.1 D pick m :=
  ⟨b,fun _ v => r.blocks.upper v,y⟩

namespace Picked
variable (r : Picked l D pick m)
include r
local notation "R" => runs l D m
local notation "Q₀" => pieces l D m
local notation "A₀" => enumerate (held (Q₀)) (Prod.fst D)
local notation "φ" => intervals l D m

theorem lists (_v : t < D.1) (b : k < (R t).1) :
    cut D t ≤ (R t).2 k ∧ (R t).2 k < cut D (t+1) ∧ pick ((R t).2 k) := by
  obtain ⟨u,w⟩ := (enumerate_spec
      (fun i => decide (cut D t ≤ i) && decide (i < cut D (t+1)) && m i) l).valid k b
  change (R t).2 k < l at u
  simp only [Bool.and_eq_true,decide_eq_true_eq] at w
  exact ⟨w.1.1,w.1.2,(r.reads _ u).mp w.2⟩

theorem locate (v : t < D.1) (a : cut D t ≤ k) (b : k < cut D (t+1)) (h : pick k) :
    ∃ j < (R t).1, (R t).2 j = k := by
  have e := b.trans_le (r.bounded _ v)
  exact (enumerate_spec
      (fun i => decide (cut D t ≤ i) && decide (i < cut D (t+1)) && m i) l).all k e
    (by simp [a,b,(r.reads _ e).mpr h])

omit r in
theorem pos (j : ℕ) (v : j < (A₀).1) :
    (A₀).2 j < D.1 ∧ 0 < (R ((A₀).2 j)).1 := by
  have x := (enumerate_spec (held (Q₀)) D.1).valid _ v
  refine ⟨x.1,?_⟩
  have a := of_decide_eq_true x.2
  change 0 < ((Q₀) ((A₀).2 j)).1 at a
  have g : (Q₀) ((A₀).2 j) = R ((A₀).2 j) := tab_in (0,fun _ => 0) (R) x.1
  rwa [g] at a

omit r in
theorem data (j : ℕ) (v : j < (φ).1) :
    block (φ) j = (A₀).2 j ∧
    start (φ) j = (R ((A₀).2 j)).2 0 ∧
    stop (φ) j = (R ((A₀).2 j)).2 ((R ((A₀).2 j)).1-1) := by
  have y := (pos (m:=m) (l:=l) (D:=D) j v).1
  have w : (φ).2 j = ((A₀).2 j,((Q₀) ((A₀).2 j)).2 0,
      ((Q₀) ((A₀).2 j)).2 (((Q₀) ((A₀).2 j)).1-1)) :=
    tab_in (0,0,0) (fun i => ((A₀).2 i,((Q₀) ((A₀).2 i)).2 0,
      ((Q₀) ((A₀).2 i)).2 (((Q₀) ((A₀).2 i)).1-1))) v
  have t : (Q₀) ((A₀).2 j) = R ((A₀).2 j) := tab_in (0,fun _ => 0) (R) y
  rw [t] at w
  rw [Hull.block,Hull.start,Hull.stop,w]
  exact ⟨rfl,rfl,rfl⟩

omit r in
theorem mono (a : k ≤ b) (v : b < (R t).1) : (R t).2 k ≤ (R t).2 b := by
  rcases a.eq_or_lt with h|h
  · exact h ▸ le_rfl
  exact (Pages.enum_lt _ _ h v).le

theorem partition : Partition D pick (φ) := by
  constructor
  · intro k v
    rw [(data k v).1]
    exact (pos _ v).1
  · intro k j e v
    rw [(data k (e.trans v)).1,(data j v).1]
    exact Pages.enum_lt _ _ e v
  · intro k v
    rw [(data k v).2.1,(data k v).2.2]
    exact mono (Nat.zero_le _) (Nat.sub_lt (pos _ v).2 (by decide))
  · intro k v i
    rw [(data k v).1,(data k v).2.1,(data k v).2.2]
    obtain ⟨h,u⟩ := pos _ v
    constructor
    · rintro ⟨a,b⟩
      have x := r.lists h u
      have y := r.lists h (Nat.sub_lt u Nat.zero_lt_one)
      exact ⟨x.1.trans a,b.trans_lt y.2.1,r.convex _ h _ _ _ x.1 a b y.2.1 x.2.2 y.2.2⟩
    rintro ⟨a,b,w⟩
    obtain ⟨j,e,rfl⟩ := r.locate h a b w
    exact ⟨mono (Nat.zero_le _) e,mono (Nat.le_sub_one_of_lt e) (Nat.sub_lt u Nat.zero_lt_one)⟩
  intro t v i a b w
  obtain ⟨j,e,_⟩ := r.locate v a b w
  have g : held (Q₀) t := by rw [held,pieces,tab_in _ _ v,decide_eq_true_eq];exact Nat.zero_lt_of_lt e
  obtain ⟨j,y,z⟩ := (enumerate_spec (held (Q₀)) D.1).all _ v g
  exact ⟨_,y,(data _ y).1.trans z⟩
end Picked

end NR15.Root.Slice
