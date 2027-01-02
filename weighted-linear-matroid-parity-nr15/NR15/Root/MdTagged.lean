import NR15.Root.MdEstimate
import NR15.Root.MdFrontier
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
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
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

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

open NR53.Wedge.Spin.Deferred.Nested.Cut

/-- The top segments of every run are located by one binary search. -/
abbrev Scale (F : Type) := Lens.Vote F × Postorder.Split.Table

def scaleAt (n : ℕ) (κ : Replace.Packet F) (b : Mem Bool)
    (D : Postorder.Split.Table) (y : Size) : Scale F :=
  ((((n,(0,0),0,fun _ => false),κ,b),y),D)

def probe (x : Scale F) (t k : ℕ) :=
  decide (cut x.2 t ≤ k) && x.1.1.judge x.1.2 k

def find (x : Scale F) (t : ℕ) := Front.Archive.cut (cut x.2 (t+1)) (probe x t)

def member (D : Postorder.Split.Table) (l : Mem ℕ) (k t : ℕ) :=
  decide (l t ≤ k) && decide (k < cut D (t+1))

def any (D : Postorder.Split.Table) (l : Mem ℕ) (k : ℕ) :=
  scan false (fun t v => v || member D l k t) D.1

def tags (x : Scale F) :=
  tab false x.1.1.depth (any x.2 (tab 0 x.2.1 (find x)))

def heavy (n : ℕ) (κ : Replace.Packet F) (b : Mem Bool) (y : Size) (k : ℕ) :=
  big y (fun i => b i.val) (Old.area n κ k)

variable {y₀ : Size}

theorem any_iff {f : Mem ℕ} :
    any D f k = true ↔ ∃ t < D.1, f t ≤ k ∧ k < cut D (t+1) := by
  unfold any
  generalize D.1 = l
  induction l with
  | zero => simp [scan]
  | succ l ih =>
    rw [scan,Bool.or_eq_true,ih,member,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro (⟨t,z,w⟩|w)
      · exact ⟨t,by omega,w⟩
      exact ⟨l,by omega,w⟩
    rintro ⟨t,z,w⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ z) with a|rfl
    · exact .inl ⟨_,a,w⟩
    exact .inr w

local notation "Y₀" => scaleAt n κ b₀ D y₀
local notation "high" => heavy n κ b₀ y₀

theorem probe_iff : probe (Y₀) t k = true ↔ cut D t ≤ k ∧ high k := by
  rw [probe,Bool.and_eq_true,decide_eq_true_eq,Lens.test _ _ _ (show (Y₀).1.1.width = n from rfl)]
  rfl

namespace Raw
variable (h : Raw n χ κ D p₀)
include h

theorem advance (e : t < D.1) (s : cut D t ≤ k) (u : k ≤ l) (b : l < cut D (t+1))
    (v : high k) : high l :=
  upward _ _ (h.inclusion e s u b) v

theorem split (e : t < D.1) :
    Front.Archive.Split (cut D (t+1)) (probe (Y₀) t) (find (Y₀) t) := by
  apply Front.Archive.split_of_monotone
  intro k l a b x
  obtain ⟨y,z⟩ := probe_iff.mp x
  exact probe_iff.mpr ⟨y.trans a,h.advance e y a b z⟩

theorem tags_eq (u : k < κ.1) : tags (Y₀) k = true ↔ high k := by
  rw [tags,tab_in _ _ (show k < (Y₀).1.1.depth from u),any_iff]
  constructor
  · rintro ⟨t,e,a,b⟩
    change t < D.1 at e
    rw [tab_in _ _ (show t < (Y₀).2.1 from e)] at a
    exact (probe_iff.mp ((h.split e).after k a b)).2
  intro a
  obtain ⟨t,e,b,c⟩ := h.blocks.inside u
  refine ⟨t,e,?_,c⟩
  rw [tab_in _ _ (show t < (Y₀).2.1 from e)]
  by_contra! q
  have v := (probe_iff (n:=n) (D:=D) (t:=t)).mpr ⟨b,a⟩
  rw [(h.split e).before _ q] at v
  contradiction

theorem picked_high : Picked κ.1 D (high) (tags (Y₀)) := by
  apply h.picked _ (fun _ w => h.tags_eq w)
  exact ⟨fun _ e _ _ _ a r q u v _ => h.advance e a r (q.trans_lt u) v⟩

def complement (l : ℕ) (u : Mem Bool) := tab false l fun i => !(u i)

theorem picked_low :
    Picked κ.1 D (fun k => ¬high k) (complement κ.1 (tags (Y₀))) := by
  apply h.picked
  · exact ⟨fun _ e _ _ _ a r q u _ v s => v (h.advance e (a.trans r) q u s)⟩
  intro k w
  rw [complement,tab_in _ _ w,← h.tags_eq (b₀:=b₀) (y₀:=y₀) w]
  simp

end Raw

omit [NeZero n] in
theorem over_divides :
    Stacks n κ (fun k => ¬high k) (high) (fun _ => True) :=
  ⟨fun _ _ => iff_of_true trivial (Or.comm.mp (Classical.em _)),
    fun _ _ a _ _ b c => b (upward _ _ c a)⟩

end NR15.Root.Slice
