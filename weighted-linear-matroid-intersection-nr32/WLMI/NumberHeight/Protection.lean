import WLMI.NumberHeight.Linear
import WLMI.ColorHeight.Factor

/-! # Combined raw real and typed arithmetic certificates -/
noncomputable section
namespace WLMI.ColorHeight
open Design NumberHeight WeightBits
variable {X Y Z : Ty} {p : Expr X Y} {q : Expr Y Z}

structure Controlled (p : Expr X Y) : Prop where
  real : Certified p
  tame : Tame p

namespace Controlled

theorem atom {o : Op X Y} (h : Basic o) : Controlled (.atom o) :=
  ⟨.atom h,.atom h⟩
theorem size : Controlled (.size (X:=X)) := ⟨.size,.size⟩
theorem slot (a : Design.Name) : Controlled (.slot (X:=X) a) := ⟨.slot a,.slot a⟩
theorem alphabet : Controlled (.alphabet (X:=X)) := ⟨.alphabet,.alphabet⟩
theorem seq (u : Controlled p) (v : Controlled q) : Controlled (.seq p q) :=
  ⟨u.real.seq v.real,u.tame.seq v.tame⟩
theorem pair {q : Expr X Z} (u : Controlled p) (v : Controlled q) :
    Controlled (.pair p q) := ⟨u.real.pair v.real,u.tame.pair v.tame⟩
theorem ite {c : Expr X .bit} {q : Expr X Y}
    (t : Controlled c) (u : Controlled p) (v : Controlled q) :
    Controlled (.ite c p q) := ⟨t.real.ite u.real v.real,t.tame.ite u.tame v.tame⟩
theorem read {a : Expr X (.tab Y)} {z : Expr X .nat}
    (u : Controlled a) (v : Controlled z) : Controlled (.read a z) :=
  ⟨u.real.read v.real,u.tame.read v.tame⟩
theorem table {a : Expr (X ⊗ₜ .nat) Y} (u : Controlled a) : Controlled (.table a) :=
  ⟨u.real.table,u.tame.table⟩
theorem loop {z : Step X Y} (u : Controlled p) (v : Controlled z) (e : Linear z) :
    Controlled (.loop p z) :=
  ⟨u.real.loop v.real,u.tame.loop v.tame e⟩

end Controlled

structure Moderate (p : Expr X .real) : Prop where
  raw : Multiplier p
  tame : Tame p
  value : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ}
    (h : 0 < N) (s : Fin N → K) (w : Design.Name → ℕ) (x : X.val K N),
    RealHeight (p.eval h s w x) (budget N)

namespace Moderate
variable {p q : Expr X .real}

theorem checked (u : Moderate p) : Controlled p := ⟨u.raw.checked,u.tame⟩
theorem zero : Moderate (.atom (X:=X) .origin) :=
  ⟨.zero,.atom trivial,fun _ _ _ _ => integral (RealAt.zero ..)⟩
theorem one : Moderate (.atom (X:=X) .unit) :=
  ⟨.one,.atom trivial,fun _ _ _ _ => integral (RealAt.one (Nat.two_pow_pos _))⟩
theorem pull {a : Expr Y X} (u : Moderate p) (ha : Controlled a) :
    Moderate (.seq a p) :=
  ⟨u.raw.pull ha.real,ha.tame.seq u.tame,fun h s w x => u.value h s w (a.eval h s w x)⟩
theorem ite {c : Expr X .bit} (t : Controlled c) (u : Moderate p) (v : Moderate q) :
    Moderate (.ite c p q) := by
  refine ⟨.ite t.real u.raw v.raw,t.tame.ite u.tame v.tame,?_⟩
  intro K _ _ N h s w x
  rw [Expr.eval]
  split
  · exact u.value h s w x
  · exact v.value h s w x

theorem inv (u : Moderate p) : Moderate (.seq p (.atom .recip)) := by
  refine ⟨u.raw.inv,?_,fun h s w x => (u.value h s w x).inv⟩
  obtain ⟨f,hf,t⟩ := u.tame
  refine ⟨_,hf.sup (((ThreadBits.Poly.const 2).mul .id).add (.const 1)),?_⟩
  intro K _ _ g N i s w h e x hx
  rw [Inspect,Inspect]
  refine ⟨⟨(t h e x hx).1.mono (le_max_left ..),?_⟩,trivial⟩
  exact larger (u.value h s w x) (le_max_of_le_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 e.bound) 1))

end Moderate

theorem Controlled.mul {p q : Expr X .real} (u : Controlled p) (v : Moderate q) :
    Controlled (.seq (.pair p q) (.atom .times)) := by
  refine ⟨u.real.mul v.raw,?_⟩
  obtain ⟨f,hf,t⟩ := u.tame.pair v.tame
  refine ⟨_,hf.sup (((ThreadBits.Poly.const 2).mul .id).add (.const 1)),?_⟩
  intro K _ _ g N i s w h e x hx
  rw [Inspect]
  refine ⟨⟨(t h e x hx).1.mono (le_max_left ..),?_⟩,trivial⟩
  exact larger (v.value h s w x) (le_max_of_le_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 e.bound) 1))

end WLMI.ColorHeight
