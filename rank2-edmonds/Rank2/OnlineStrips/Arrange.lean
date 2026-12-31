import Rank2.OnlineStrips.Correct

/-! Build all indices for the new curtain. Only occupied positions
are visited by the numerical update. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open scoped Classical

structure Packet (A : Wire) (t : Group Y e) where
  layout : Layout Y
  book : Balanced.Layout Ref.idx (Renovate.order Y)
  dir : Directory (Curtain.materialize (Group.value A t))
  sites : Range (Subtype (Hit (Renovate.load (Group.value A t))))

namespace Packet
variable {t : Group Y e}

@[macro_inline] def bundle (p : Packet A t) : Result A Y e :=
  some ⟨t,p.layout,p.book,p.dir⟩

variable (A : Wire) (x : Layout Y) (k : Columns e) (t : Group Y e)

structure Context (m p : ℕ) (I : Type) where
  Y : Memory m p
  e : I → Line m

@[macro_inline] def prepare (d : Balanced.Layout Ref.idx (Renovate.order Y)) (u : ℕ) :
    Run (Packet A t) :=
  let v := Group.headers (A:=A) d t le_rfl
  let a := Directory.make (s:=Curtain.materialize (Group.value A t)) x k v
  let z := Rows.list (Row.find x a.val)
  .step ⟨x,d,a.val,z.val⟩ (u+a.work+z.work+128)

def units (m n : ℕ) := 3*limit (2*m)*(m+1)*(n+1)

theorem paid (d : Balanced.Layout Ref.idx (Renovate.order Y)) (u : ℕ)
    (hc : u ≤ 22000*limit m*(m+1)) :
    (prepare A x k t d u).work ≤ units m (Fintype.card I)*16384 ∧ (prepare A x k t d u).peak = 0 := by
  let v := Group.headers (A:=A) d t le_rfl
  let a := Directory.make (s:=Curtain.materialize (Group.value A t)) x k v
  have ha := (Directory.fee (s:=Curtain.materialize (Group.value A t)) x k v).1
  have hz := (Rows.list_fee (Row.find x a.val)).1
  refine ⟨?_,rfl⟩

  change u+a.work+(Rows.list (Row.find x a.val)).work+128 ≤ _
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hc ha) hz) _).trans ?_
  have h₁ : limit m ≤ limit (2*m) := limit_mono (by omega)
  have h₂ : 1 ≤ limit (2*m) := by unfold limit;omega
  have h₃ : 1 ≤ limit (2*m)*(m+1) := by nlinarith
  have h₄ := Nat.mul_le_mul_right (m+1) h₁
  unfold units Directory.price
  nlinarith [Nat.zero_le (limit (2*m)*(m+1)*Fintype.card I)]

abbrev Priced (A : Wire) (t : Group Y e) :=
  {o : Run (Packet A t) //
    o.work ≤ units m (Fintype.card I)*16384 ∧ o.peak = 0}

@[noinline,nospecialize] def assemble (g : Guard (Context m p I))
    (x : Layout g.spec.Y) (k : Columns g.spec.e) (t : Group g.spec.Y g.spec.e)
    (d : Balanced.Layout Ref.idx (Renovate.order g.spec.Y))
    (u : ℕ) (hu : u ≤ 22000*limit m*(m+1)) :
    Priced A t :=
  ⟨prepare A x k t d u,paid A x k t d u hu⟩

@[macro_inline] def full : Priced A t :=
  let c := Roots.build x
  let d := Roots.book x c.val
  Guard.call (P:=fun g : Context m p I =>
    Layout g.Y → Columns g.e → ∀ t : Group g.Y g.e,
    Balanced.Layout Ref.idx (Renovate.order g.Y) →
      ∀ u : ℕ, u ≤ 22000*limit m*(m+1) → Priced A t)
    (assemble A) ⟨Y,e⟩ x k t d c.work (Roots.cost x).1

@[macro_inline] def setup : Run (Packet A t) := (full A x k t).val

theorem price :
    (setup A x k t).work ≤ units m (Fintype.card I)*16384 ∧
    (setup A x k t).peak = 0 := (full A x k t).property

end Packet
end Rank2.OnlineStrips
