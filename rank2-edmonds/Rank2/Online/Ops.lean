import Rank2.Online.Program

/-! Arithmetic and register instructions. Each scalar instruction includes
a fixed allowance for constructing and invoking its closures. -/
set_option autoImplicit false
namespace Rank2.Online
variable {K I J : Type} {N c a b d n : ℕ} {A B C : Wire}

theorem Same.bind {p q : Run I} {f g : I → Run J} (h : Same p q)
    (hk : ∀ i, Same (f i) (g i)) : Same (p.bind f) (q.bind g) := by
  simp only [Same,Run.bind,h.1,h.2,(hk _).1,(hk _).2,and_self]

theorem Same.step {i : I} {u v : ℕ} : Same (Run.step i n u) (Run.step i n v) :=
  ⟨rfl,rfl⟩

theorem Credit.base (N : ℕ) (hc : 0 < c) (hu : 0 < n) :
    Credit N c 0 n 32 := by
  have h := (Credit.sm N c (show 32 ≤ 16384 by decide)).cost hu hc
  rwa [Nat.zero_add] at h

theorem small (N : ℕ) : 32 ≤ rate N :=
  Nat.le_trans (by decide) (rate_large N)

namespace Sim
variable {p : Run (Storage A K)} {q : Run (Storage B K)}
    {r : Run (A K)} {s : Run (B K)}

theorem unary {f : Storage A K → Run (Storage B K)} {g : A K → Run (B K)}
    (h : Sim N c a A p r) (hc : a+1 ≤ c)
    (t : Rep (N+r.work) B (f p.val).val (g r.val).val)
    (e : (f p.val).peak = (g r.val).peak)
    (u : (f p.val).work ≤ rate (N+r.work))
    (w : 0 < (g r.val).work) :
    Sim N c 0 B (p.bind f) (r.bind g) :=
  ⟨t.mono (by rw [Run.bind_work];omega),congrArg₂ max h.peak e,
    (h.paid.tick u).cost w hc⟩

theorem binary {f : Storage A K → Storage B K → Run (Storage C K)}
    {g : A K → B K → Run (C K)}
    (h : Sim N c a A p r) (k : Sim N c b B q s) (hc : a+b+1 ≤ c)
    (t : Rep (N+(r.work+s.work)) C (f p.val q.val).val (g r.val s.val).val)
    (e : (f p.val q.val).peak = (g r.val s.val).peak)
    (u : (f p.val q.val).work ≤ rate (N+(r.work+s.work)))
    (w : 0 < (g r.val s.val).work) :
    Sim N c 0 C (p.bind fun x => q.bind (f x)) (r.bind fun x => s.bind (g x)) := by
  refine ⟨t.mono (by simp only [Run.bind_work];omega),congrArg₂ max h.peak
    (congrArg₂ max k.peak e),?_⟩
  simp only [Run.bind_work,← Nat.add_assoc]
  exact ((h.paid.plus k.paid (by omega)).tick u).cost w hc

end Sim
namespace EC

@[macro_inline] def number (i : ℕ) (hc : 0 < c := by decide) :
    EC (Code.number (A:=A) i) c 0 where
  run _ _ := .step i 32
  ok := fun _ _ _ _ => ⟨rfl,rfl,Credit.base _ hc Nat.zero_lt_one⟩
  same := fun _ _ _ => .step

@[macro_inline] def addr [Fintype I] (i : I) (hc : 0 < c := by decide) :
    EC (Code.addr (A:=A) i) c 0 where
  run _ _ := .step i 32
  ok := fun _ _ _ _ => ⟨rfl,rfl,Credit.base _ hc Nat.zero_lt_one⟩
  same := fun _ _ _ => .step

@[macro_inline] def flag (i : Bool) (hc : 0 < c := by decide) :
    EC (Code.flag (A:=A) i) c 0 where
  run _ _ := .step i 32
  ok := fun _ _ _ _ => ⟨rfl,rfl,Credit.base _ hc Nat.zero_lt_one⟩
  same := fun _ _ _ => .step

@[macro_inline] def lit (i : Bool) (hc : 0 < c := by decide) :
    EC (Code.lit (A:=A) i) c 0 where
  run h _ := let y := if i then 1 else 0; .step y 32 (h y)
  ok := fun _ _ _ _ => ⟨rfl,rfl,Credit.base _ hc Nat.zero_lt_one⟩
  same := fun _ _ _ => .step

@[macro_inline] def op (o : Arith) {p q : Code A Scalar}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.op o p q) c 0 where
  run h x := (e.run h x).bind fun y => (f.run h x).bind fun z =>
    let u := o.eval y z
    .step u 32 (h u)
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.binary (e.ok h hx) (f.ok h hx) hc ?_ ?_ (small _) ?_
    · simp only [Run.step,Rep,(e.ok h hx).rep.scalar,(f.ok h hx).rep.scalar]
    · simp only [Run.step,(e.ok h hx).rep.scalar,(f.ok h hx).rep.scalar]
    · change 0 < o.cost
      cases o <;> decide
  same := fun h g x => (e.same h g x).bind fun _ => (f.same h g x).bind fun _ => .step

@[macro_inline] def isZero {p : Code A Scalar} (e : EC p c a)
    (hc : a+1 ≤ c := by decide) : EC (.isZero p) c 0 where
  run h x := (e.run h x).bind fun y => .step (decide (y=0)) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.unary (e.ok h hx) hc ?_ rfl (small _) Nat.zero_lt_one
    simp only [Run.step,Rep,(e.ok h hx).rep.scalar]
  same := fun h g x => (e.same h g x).bind fun _ => .step


@[macro_inline] def plus {p q : Code A Index}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.plus p q) c 0 where
  run h x := (e.run h x).bind fun u => (f.run h x).bind fun v => .step (u+v) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.binary (e.ok h hx) (f.ok h hx) hc ?_ rfl (small _) Nat.zero_lt_one
    simp only [Run.step,Rep,(e.ok h hx).rep.addr,(f.ok h hx).rep.addr]
  same := fun h g x => (e.same h g x).bind fun _ => (f.same h g x).bind fun _ => .step

@[macro_inline] def minus {p q : Code A Index}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.minus p q) c 0 where
  run h x := (e.run h x).bind fun u => (f.run h x).bind fun v => .step (u-v) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.binary (e.ok h hx) (f.ok h hx) hc ?_ rfl (small _) Nat.zero_lt_one
    simp only [Run.step,Rep,(e.ok h hx).rep.addr,(f.ok h hx).rep.addr]
  same := fun h g x => (e.same h g x).bind fun _ => (f.same h g x).bind fun _ => .step

@[macro_inline] def le {p q : Code A Index}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.le p q) c 0 where
  run h x := (e.run h x).bind fun u => (f.run h x).bind fun v => .step (decide (u ≤ v)) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.binary (e.ok h hx) (f.ok h hx) hc ?_ rfl (small _) Nat.zero_lt_one
    simp only [Run.step,Rep,(e.ok h hx).rep.addr,(f.ok h hx).rep.addr]
  same := fun h g x => (e.same h g x).bind fun _ => (f.same h g x).bind fun _ => .step

@[macro_inline] def bounded {p : Code A Index} (e : EC p c a) (z : Fin n)
    (hc : a+1 ≤ c := by decide) : EC (.bounded p z) c 0 where
  run h x := (e.run h x).bind fun i => .step (if hi : i < n then ⟨i,hi⟩ else z) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.unary (e.ok h hx) hc ?_ rfl (small _) (show 0 < 2 by decide)
    simp only [Run.step,Rep,(e.ok h hx).rep.addr]
  same := fun h g x => (e.same h g x).bind fun _ => .step

@[macro_inline] def toNat {p : Code A (Addr (Fin n))} (e : EC p c a)
    (hc : a+1 ≤ c := by decide) : EC (.toNat p) c 0 where
  run h x := (e.run h x).bind fun i => .step (i.val) 32
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run]
    refine Sim.unary (e.ok h hx) hc ?_ rfl (small _) Nat.zero_lt_one
    simp only [Run.step,Rep,(e.ok h hx).rep.addr]
  same := fun h g x => (e.same h g x).bind fun _ => .step

@[macro_inline] def add {p q : Code A Scalar}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.add p q) c 0 := op .add e f hc

@[macro_inline] def sub {p q : Code A Scalar}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.sub p q) c 0 := op .sub e f hc

@[macro_inline] def mul {p q : Code A Scalar}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.mul p q) c 0 := op .mul e f hc

@[macro_inline] def divide {p q : Code A Scalar}
    (e : EC p c a) (f : EC q c b) (hc : a+b+1 ≤ c := by decide) :
    EC (.divide p q) c 0 := op .div e f hc

end EC
end Rank2.Online
