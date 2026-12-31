import NR53.Accounting

/-! W.4, on arbitrary finite prefixes. These are counting lemmas on
mathematical state transitions. Basic operation time is a separate quantity
defined by Code.run. -/
set_option autoImplicit false
namespace NR53
open Finset

structure Counts where
  gain : ℕ
  area : ℕ
  added : ℕ
  removed : ℕ
  special : ℕ

def Counts.zero : Counts := ⟨0,0,0,0,0⟩

def Counts.append (b d : Counts) : Counts :=
  ⟨b.gain+d.gain,b.area+d.area,b.added+d.added,b.removed+d.removed,b.special+d.special⟩

namespace Snapshot
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {X Y Z : Snapshot r p e} {b d : Counts}

/-- Numerical transitions. The common motion is allowed to stop part-way.
The special motion includes its clearing exchange and simplification.
Reorganization with unchanged residual data is a zero-width case. -/
inductive Action (A : Mat F r p) (c : Fin p → ℤ) :
    Snapshot r p e → Snapshot r p e → Counts → Prop where
  | move {X Y : Snapshot r p e} (δ g : ℕ)
      (ok : Y.valid A c)
      (chosen : X.chosen = Y.chosen) (marks : X.marks = Y.marks)
      (keep : Y.live = X.live) (small : Y.vertices ≤ X.vertices)
      (inc : ∀ i ∈ X.live, Y.dual.price i - X.dual.price i ≤ δ)
      (exact_gain : cost Y.dual.price X.live - cost X.dual.price X.live +
        Y.dual.total - X.dual.total = g)
      (progress : X.live.card * δ ≤ 16*g) :
      Action A c X Y ⟨g,X.live.card*δ,0,0,0⟩
  | tie {X : Snapshot r p e} {K T}
      (h : Tight A (markedCost c X.marks) X.dual X.chosen X.live K T) :
      Action A c X {X with chosen := K, live := T} Counts.zero
  | watch {X : Snapshot r p e} (H : Selection p) :
      Action A c X {X with marks := align X.chosen X.marks H}
        ⟨0,0,(align X.chosen X.marks H \ X.marks).card,
          (X.marks \ align X.chosen X.marks H).card,0⟩
  | shrink {X Y : Snapshot r p e}
      (ok : Y.valid A c) (eq : X.amount c = Y.amount c)
      (marks : X.marks = Y.marks) (sub : Y.live ⊆ X.live)
      (small : 8*Y.vertices ≤ 7*X.vertices) (pos : 0 < X.vertices) :
      Action A c X Y ⟨0,0,0,0,1⟩

structure Account (A : Mat F r p) (c : Fin p → ℤ)
    (X Y : Snapshot r p e) (b : Counts) : Prop where
  valid : Y.valid A c
  sub : Y.live ⊆ X.live
  budget : Covers A c X Y b.gain
  area : b.area ≤ 16*b.gain
  marks : X.marks.card + b.added = Y.marks.card + b.removed
  balance : Y.amount c + 4*b.added = X.amount c + b.gain
  rare : layer Y.vertices + b.special ≤ layer X.vertices

theorem Action.account (a : Action A c X Y b) (x : X.valid A c) : Account A c X Y b := by
  cases a with
  | @move Y δ g ok chosen marks keep small inc gain gr =>
    refine ⟨ok,by rw [keep],common c keep small inc gain gr,gr,?_,?_,layer_mono small⟩
    · simp [marks]
    · change Y.amount c + 4*((0:ℕ):ℤ) = X.amount c + g
      unfold amount potential
      rw [chosen,marks,keep]
      omega
  | @tie K T h =>
    have y := Feasible.exchange x h
    have eq : X.amount c = ({X with chosen := K, live := T} : Snapshot r p e).amount c :=
      (sub_eq_zero.mp h.exactCost).symm
    refine ⟨y,h.sub,eliminate x y rfl h.sub le_rfl eq,le_rfl,rfl,?_,le_rfl⟩
    simp only [Counts.zero,Nat.cast_zero,mul_zero,add_zero,eq]
  | @watch H =>
    let Y := align X.chosen X.marks H
    have obs : Observe X.chosen X.marks Y := observe_align _ _ _
    refine ⟨Feasible.observe x obs,Subset.refl _,unchanged c rfl rfl le_rfl,le_rfl,?_,?_,le_rfl⟩
    · change X.marks.card + (Y \ X.marks).card = Y.card + (X.marks \ Y).card
      have := card_sdiff_add_card_inter Y X.marks
      have e' := card_sdiff_add_card_inter X.marks Y
      rw [inter_comm] at e'
      omega
    · change potential (markedCost c Y) X.dual X.chosen X.live + 4*(Y \ X.marks).card =
        potential (markedCost c X.marks) X.dual X.chosen X.live + ((0:ℕ):ℤ)
      rw [obs.potential]
      omega
  | @shrink Y ok eq marks sub small pos =>
    have lt : layer Y.vertices < layer X.vertices := layer_lt (by omega)
    have ht := layer_mono (card_le_card sub)
    exact ⟨ok,sub,reset x ok eq (by unfold level; omega),le_rfl,
      by simp [marks],by simp [eq],lt⟩

theorem Account.append (a : Account A c X Y b) (d' : Account A c Y Z d) :
    Account A c X Z (b.append d) := by
  refine ⟨d'.valid,Subset.trans d'.sub a.sub,?_,?_,?_,?_,?_⟩
  · intro J T w
    obtain ⟨K,S,h,he⟩ := d'.budget _ _ w
    obtain ⟨B,I,v,ve⟩ := a.budget _ _ h
    exact ⟨B,I,v,by simp only [Counts.append]; omega⟩
  · have := a.area
    have := d'.area
    simp only [Counts.append]
    omega
  · have := a.marks
    have := d'.marks
    simp only [Counts.append]
    omega
  · have := a.balance
    have := d'.balance
    simp only [Counts.append]
    omega
  · have := a.rare
    have := d'.rare
    simp only [Counts.append]
    omega

inductive Prefix (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) :
    Snapshot r p e → Counts → Prop where
  | start (x : X.valid A c) : Prefix A c X X Counts.zero
  | more {Y Z : Snapshot r p e} {b d}
      (pre : Prefix A c X Y b) (a : Action A c Y Z d) : Prefix A c X Z (b.append d)

theorem Prefix.origin (h : Prefix A c X Y b) : X.valid A c := by
  induction h with
  | start x => exact x
  | more _ _ ih => exact ih

theorem Prefix.account (h : Prefix A c X Y b) : Account A c X Y b := by
  induction h with
  | start x =>
    exact ⟨x,Subset.refl _,unchanged _ rfl rfl le_rfl,le_rfl,rfl,by simp [Counts.zero],le_rfl⟩
  | more _ a ih => exact ih.append (a.account ih.valid)

theorem Prefix.estimate (h : Prefix A c X Y b) :
    (b.gain:ℤ) + 2*X.amount c ≤ 2*Y.amount c + 4*r + X.reserve := by
  have facts := h.account
  obtain ⟨J,S,u,hb⟩ := facts.budget _ _ facts.valid.self_witness
  have := h.origin.lower_score u
  have := facts.valid.upper_score
  have hy : 0 ≤ Y.reserve := by unfold reserve; positivity
  omega

theorem Prefix.ceiling (h : Prefix A c X Y b) {K : Selection p}
    (hk : Completed A K ∅) :
    Y.amount c ≤ 4*cost c K :=
  (Feasible.bound h.account.valid hk).trans (mark_ceiling c Y.marks K)

/-- W6 with explicit constants independent of the input, the count of
observations and the length of this prefix. -/
theorem Prefix.w6 (h : Prefix A c X Y b) {K : Selection p}
    (full : Completed A K ∅) (start : 4*cost c K ≤ X.amount c + 12*r)
    (unmarked : X.marks = ∅) (small : X.vertices ≤ 2*r) :
    b.area + (b.added+b.removed) ≤ 15000*r*logFactor r ∧
    b.special ≤ 96*logFactor r ∧ b.gain ≤ 800*r*logFactor r := by
  have facts := h.account
  have hb := h.estimate
  have endcap := h.ceiling full
  have balance := facts.balance
  have le := facts.area
  have rare := facts.rare
  have marks := facts.marks
  rw [unmarked,card_empty] at marks
  have vr := layer_bound small
  have l := logFactor_pos r
  have lr := Nat.mul_le_mul_left r l
  have rs : X.reserve ≤ ((768*r*logFactor r:ℕ):ℤ) := by
    calc
      _ ≤ 4*(r:ℤ)*((192 * logFactor r : ℕ):ℤ) :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast level_bound X small) (by omega)
      _ = _ := by push_cast; ring
  simp only [Nat.mul_assoc] at rs ⊢
  omega

end Snapshot
end NR53
