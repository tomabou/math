import Rank2.UniformForest.Bench
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

namespace Pivot
variable {I : Type} {σ : Fin n ≃ I} {pos : I → Fin m}


structure Directory (σ : Fin n ≃ I) (pos : I → Fin m) where
  labels : Slots.Book n m
  valid : labels.Valid
  occupies : ∀ i, labels.owners.get i = some (pos (σ i))

def prepare (σ : Fin n ≃ I) (pos : I → Fin m) : Run (Directory σ pos) :=
  let r := fill (fun i => Run.step (some (pos (σ i))) 48)
  let t := Slots.build r.val
  ⟨⟨t.val,(Slots.build_ok r.val).val.2,by
    have h := fill_ok (w:=48) (b:=0)
      (f:=fun i => Run.step (some (pos (σ i))) 48)
      (P:=fun i z => z=some (pos (σ i))) fun i => ⟨rfl,le_rfl,le_rfl⟩
    intro i
    rw [(Slots.build_ok r.val).val.1]
    exact h.val i⟩,r.work+t.work+16,max r.peak t.peak⟩

abbrev stageW (n m : ℕ) := fillW n 48+Slots.buildW n m+16

theorem stage_ok (σ : Fin n ≃ I) (pos : I → Fin m) :
    OnlineLocal.Charge (prepare σ pos) (stageW n m) := by
  have h := fill_ok (w:=48) (b:=0) (f:=fun i => Run.step (some (pos (σ i))) 48)
    (P:=fun i z => z=some (pos (σ i))) fun i => ⟨rfl,le_rfl,le_rfl⟩
  have h' := Slots.build_ok (fill fun i => Run.step (some (pos (σ i))) 48).val
  exact ⟨Nat.add_le_add_right (Nat.add_le_add h.work h'.work) _,
    Nat.eq_zero_of_le_zero (max_le h.peak h'.peak)⟩

namespace Directory

variable (u : Directory σ pos)

def check : Run Bool :=
  Activation.every fun r => Run.step (decide (u.labels.count r ≤ 1)) 16

theorem unique_iff : Function.Injective pos ↔ ∀ r, u.labels.count r ≤ 1 := by
  constructor
  · intro hi r
    by_contra! hh
    let z : Fin (u.labels.count r) := ⟨0,by omega⟩
    let o : Fin (u.labels.count r) := ⟨1,hh⟩
    have hf (k : Fin (u.labels.count r)) : pos (σ (u.valid.point r k)) = r :=
      Option.some.inj ((u.occupies _).symm.trans (u.valid.belongs r k).1)
    have := (u.valid.increasing r).injective (σ.injective (hi ((hf z).trans (hf o).symm)))
    exact Nat.zero_ne_one (congrArg Fin.val this)
  intro h i j he
  obtain ⟨x,rfl⟩ := σ.surjective i
  obtain ⟨y,rfl⟩ := σ.surjective j
  obtain ⟨a,ha⟩ := u.valid.occurrence (pos (σ x)) (u.occupies x)
  obtain ⟨b,hb⟩ := u.valid.occurrence (pos (σ x))
    ((u.occupies y).trans (congrArg some he.symm))
  have : a = b := Fin.ext (by have := h (pos (σ x)); omega)
  rw [←ha,←hb,this]

theorem checked :
    Post u.check (sweepW m 18) 0 (fun b => b=true ↔ Function.Injective pos) := by
  simp only [unique_iff u]
  exact Activation.every_ok (fun i => ⟨decide_eq_true_iff,le_rfl,le_rfl⟩)

@[macro_inline] def source (hu : Function.Injective pos) :
    Catalog id (⟨pos,hu⟩ : I ↪ Fin m) where
  flag i := decide (0 < u.labels.count i)
  valid i := by
    rw [decide_eq_true_iff]
    constructor
    · intro h
      let k := u.valid.point i ⟨0,h⟩
      exact ⟨σ k,Option.some.inj ((u.occupies k).symm.trans (u.valid.belongs i ⟨0,h⟩).1)⟩
    rintro ⟨x,rfl⟩
    obtain ⟨j,rfl⟩ := σ.surjective x
    obtain ⟨k,_⟩ := u.valid.occurrence (pos (σ j)) (u.occupies j)
    exact Nat.zero_lt_of_lt k.isLt
  name := pos
  code _ := rfl
  atKey i hi := σ (u.valid.point i ⟨0,of_decide_eq_true hi⟩)
  lift i hi := Option.some.inj ((u.occupies _).symm.trans
    (u.valid.belongs i ⟨0,of_decide_eq_true hi⟩).1)

end Directory

end Pivot

end Handover
end Rank2.UniformForest.Interior
