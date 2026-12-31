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


@[macro_inline] def indexed {I J : Type} {e : I → Line m} (k : J ≃ I)
    (x : Columns e) : Columns (e ∘ k) where
  slots := ⟨x.slots.size,k.symm ∘ x.slots.get⟩
  order := by
    refine ⟨?_,k.symm.surjective.comp x.order.onto⟩
    intro i j h
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using x.order.strict h
  value := x.value ∘ k
  correct i := x.correct (k i)

@[macro_inline] def guestOf (z : Resident s) : Guest m p :=
  ⟨Guard.wrap s,Eq.mp (congrArg Resident (Guard.spec_wrap s).symm) z⟩

theorem guestOf_ok (z : Resident s) :
    viewScene (.inr (guestOf z)) = Scene.run s :=
  congrArg Scene.run (Guard.spec_wrap s)

abbrev Bound (s : Lane m p) (k : ℕ) := Fintype.card s.I ≤ width m ∧ Fintype.card s.J ≤ width m ∧
        s.delay ≤ width m ∧ k ≤ width m

noncomputable abbrev shorter (s : Lane m p) (k : ℕ) :=
  {(Rename.lane s) with spent := k}

@[macro_inline] def shorterColumns (t : Bench s) :
    Columns (Rename.lane s).e := by
  change Columns (s.e ∘ Rename.order s.I)
  rw [←(indexOrder t.rows).2]
  exact indexed (indexOrder t.rows).val t.column

@[macro_inline] def shrink (t : Bench s) (k : ℕ) (h : Bound s k)
    (i : Indexed (Fin (Fintype.card s.I)) inferInstance) (hi : fee i = 1)
    (j : Indexed (Fin (Fintype.card s.J)) inferInstance) (hj : fee j = 1) :
    Resident (shorter s k) where
  files := ⟨t.files.known,t.files.pin,t.files.annex,t.files.ledger⟩
  origin := ⟨t.before,t.banked,t.listed,k,rfl⟩
  depth := t.depth
  held := t.held
  rows := i
  cols := j
  column := shorterColumns t
  finalMap := t.finalMap ∘ (indexOrder t.cols).val
  finalOK := by
    rw [t.finalOK,(indexOrder t.cols).2]
    rfl
  ready := ready t.rows t.ready
  cloth := t.cloth
  clothOK := t.clothOK
  leftFee := hi
  rightFee := hj
  leftSpan := h.1
  rightSpan := h.2.1
  first := (Fintype.card_fin _).le.trans h.1
  second := (Fintype.card_fin _).le.trans h.2.1
  checked := h.2.2.1

@[noinline,nospecialize] def switch (w : Guard (Lane m p)) (t : Bench w.spec)
    (k : ℕ) (h : Bound w.spec k)
    (i : Indexed (Fin (Fintype.card w.spec.I)) inferInstance) (hi : fee i = 1)
    (j : Indexed (Fin (Fintype.card w.spec.J)) inferInstance) (hj : fee j = 1) : Resident (shorter w.spec k) :=
  shrink t k h i hi j hj

end Handover
end Rank2.UniformForest.Interior
