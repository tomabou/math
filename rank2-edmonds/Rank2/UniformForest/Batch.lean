import Rank2.UniformForest.Slots

/-! Exact trace and charge of the dependent label sweep. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {N c : ℕ}
    {A : Wire} {x : A K}
    {I J : Type} {i : I} {f : Select A I}
    {v : Run α}


namespace Marks

variable {σ : I ↪ Fin m} {V : I → Type}
    {jobs : ∀ i, Select A (V i)} {R : I → α → Prop}
    {z : α} {read : Fin m → Option I} {draw : ∀ i, {t : α // R i t} → V i}


variable (z) (s : Series jobs draw c b) (h : K → ℕ) (y : Storage A K) (hr : Checked σ read)

@[macro_inline] def batch : Run (VectorAt σ R z) :=
  let t := fill (slot z read s h y)
  ⟨⟨t.val,by
    intro i
    rw [show t.val.get (σ i) = ((s i).run h y).val.val from
      (Measure.value _ _).trans (read_slot z s h y hr i)]
    exact ((s i).run h y).val.property,
    by
      intro v hv
      dsimp only [t]
      rw [Measure.value,slot_idle z s h y hr v hv]
      rfl⟩,
    t.work,t.peak⟩

theorem batch_same (g : K → ℕ) :
    Online.Same (batch z s h y hr) (batch z s g y hr) := by
  have hh := UniformDense.fill_same (f:=slot z read s h y) (f':=slot z read s g y)
    (fun v => ⟨(slot_same z read s h y g v).1,(slot_same z read s h y g v).2⟩)
  refine ⟨?_,hh.work⟩
  have ext : ∀ a d : VectorAt σ R z, a.data = d.data → a=d := by
    rintro ⟨a,_,_⟩ ⟨d,_,_⟩ e
    cases (show a=d from e)
    rfl
  exact ext _ _ hh.val

variable [Fintype I]

theorem batch_ok (hx : Rep N A y x) :
    Names N c (m*(b+1+1)+1) h (Flow.collect jobs) x
      (VectorAt.view draw (batch z s h y hr).val) (batch z s h y hr) := by
  have hi : Names.Idle σ (slot z read s h y) := by
    intro v hv
    rw [slot_idle z s h y hr v hv]
    exact ⟨show 48 ≤ 1024 by decide,rfl⟩
  have hv : VectorAt.view draw (batch z s h y hr).val =
      fun i => draw i ((s i).run h y).val := by
    funext i
    apply congrArg (draw i)
    apply Subtype.ext
    exact (Measure.value _ _).trans (read_slot z s h y hr i)
  rw [hv]
  choose w hw hp using here z s h y hr hx
  refine ⟨_,?_,hi.paid hp⟩
  rw [show (batch z s h y hr).peak = _ from hi.peak]
  exact Trace.collect hw

@[macro_inline] def complete (s : Series jobs draw c b) (hr : Checked σ read) :
    Marks (Flow.collect jobs) (VectorAt.view (σ:=σ) (z:=z) draw) c (m*(b+1+1)+1) where
  run h y := batch z s h y hr
  ok := by
    intro K _ _ N h x y hx
    exact batch_ok z s h y hr hx
  same h g y := batch_same z s h y hr g

end Marks
end Rank2.UniformForest
