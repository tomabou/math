import Rank2.UniformForest.Series

/-! Collect a dependent family of labels with the same physical format
at every index. Slots not used by any job receive one fixed blank. -/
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


structure VectorAt (σ : I ↪ Fin m) (R : I → α → Prop) (z : α) where
  data : Vector α m
  valid : ∀ i, R i (data.get (σ i))
  idle : ∀ v, v ∉ Set.range σ → data.get v = z

@[macro_inline] def VectorAt.atJob (u : VectorAt σ R z) (i : I) : {t // R i t} :=
  ⟨_,u.valid i⟩

def VectorAt.view (draw : ∀ i, {t : α // R i t} → V i) (u : VectorAt σ R z) (i : I) :=
  draw i (u.atJob i)

def Checked (σ : I ↪ Fin m) (read : Fin m → Option I) :=
  ∀ v i, read v = some i ↔ v = σ i

theorem Checked.inactive (hr : Checked σ read) {v : Fin m} (hv : v ∉ Set.range σ) :
    read v = none := by
  cases h : read v with
  | none => rfl
  | some i => exact (hv ⟨i,((hr _ _).mp h).symm⟩).elim

abbrev Series (jobs : ∀ i, Select A (V i)) (draw : ∀ i, {t : α // R i t} → V i)
    (c b : ℕ) := ∀ i, Marks (jobs i) (draw i) c b

variable (z read) (s : Series jobs draw c b)
    (h : K → ℕ) (y : Storage A K)

@[macro_inline] def slot (v : Fin m) : Run α :=
  match read v with
  | none => .step z 48
  | some i =>
    let t := (s i).run h y
    ⟨t.val.val,t.work+512,t.peak⟩

theorem slot_same (g : K → ℕ) (v : Fin m) :
    Online.Same (slot z read s h y v) (slot z read s g y v) := by
  unfold slot
  cases read v with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    have ht := (s i).same h g y
    exact ⟨congrArg Subtype.val ht.1,congrArg (·+512) ht.2⟩

variable {read} (hr : Checked σ read)
include hr
theorem read_slot (i : I) :
    (slot z read s h y (σ i)).val = ((s i).run h y).val.val := by
  rw [slot,(hr _ _).mpr rfl]

theorem slot_idle (v : Fin m) (hv : v ∉ Set.range σ) :
    slot z read s h y v = Run.step z 48 := by
  rw [slot,hr.inactive hv]

omit hr in
theorem here (hr : Checked σ read) (hx : Rep N A y x) (i : I) :
    Names N c (b+1) h (jobs i) x (draw i ((s i).run h y).val) (slot z read s h y (σ i)) := by
  rw [slot,(hr _ _).mpr rfl]
  obtain ⟨q,hq,hp⟩ := (s i).ok h hx
  exact ⟨q,hq,hp.charge (by decide)⟩

end Marks
end Rank2.UniformForest
