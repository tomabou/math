import Rank2.Online.Credit

/-! Online implementations of the source language. The source term is
a proof index only. Each method constructs a closure that performs one
execution, without generating the branches it does not visit. -/
set_option autoImplicit false
namespace Rank2.Online
variable {K I J : Type} {N c a b d : ℕ} {A B C : Wire}

/-- Height instrumentation does not affect the data or the control flow. -/
def Same (p q : Run I) := p.val = q.val ∧ p.work = q.work

/-- Execution of a closure and its continuation with explicit bookkeeping. -/
def chain (p : Run I) (f : I → Run J) : Run J :=
  let q := f p.val
  ⟨q.val,p.work+q.work+16,max p.peak q.peak⟩

theorem Same.chain {p q : Run I} {f g : I → Run J} (h : Same p q)
    (hk : ∀ i, Same (f i) (g i)) : Same (chain p f) (chain q g) := by
  simp only [Same,Online.chain,h.1,h.2,(hk _).1,(hk _).2,and_self]

def join (p : Run I) (q : Run J) : Run (I × J) :=
  ⟨(p.val,q.val),p.work+q.work+16,max p.peak q.peak⟩

theorem Same.join {p p' : Run I} {q q' : Run J} (h : Same p p') (g : Same q q') :
    Same (join p q) (join p' q') := by
  simp only [Same,Online.join,h.1,h.2,g.1,g.2,and_self]

structure Sim (N c b : ℕ) (A : Wire) (t : Run (Storage A K)) (r : Run (A K)) : Prop where
  rep : Rep (N+r.work) A t.val r.val
  peak : t.peak = r.peak
  paid : Credit N c b r.work t.work

namespace Sim
variable {t : Run (Storage A K)} {r : Run (A K)}

theorem mono (h : Sim N c a A t r) (hd : c ≤ d) (hb : a ≤ b) : Sim N d b A t r :=
  ⟨h.rep,h.peak,h.paid.mono hd hb⟩

theorem tick {u : ℕ} (h : Sim N c a A t r) (hu : u ≤ 16384 := by decide) :
    Sim N c (a+1) A ⟨t.val,t.work+u,t.peak⟩ r :=
  ⟨h.rep,h.peak,h.paid.charge hu⟩

theorem chain {f : Storage A K → Run (Storage B K)} {g : A K → Run (B K)}
    (h : Sim N c a A t r)
    (hk : Sim (N+r.work) c b B (f t.val) (g r.val)) :
    Sim N c (a+b+1) B (chain t f) (r.bind g) :=
  ⟨hk.rep.mono (by simp only [Run.bind_work,Nat.add_assoc];exact le_rfl),
    congrArg₂ max h.peak hk.peak,
    h.paid.join hk.paid le_rfl (by decide)⟩

theorem join {u : Run (Storage B K)} {s : Run (B K)}
    (h : Sim N c a A t r) (g : Sim N c b B u s) :
    Sim N c (a+b+1) (Both A B) (join t u)
      (r.bind (fun x => s.bind (fun y => .pure (x,y)))) := by
  simp only [Run.bind,Run.pure,Nat.add_zero,Nat.max_zero]
  exact ⟨(h.rep.mono (by dsimp;omega)).pair (g.rep.mono (by dsimp;omega)),
    congrArg₂ max h.peak g.peak,h.paid.join g.paid (by omega) (by decide)⟩

end Sim

structure EC (p : Code A B) (c b : ℕ) where
  run : ∀ {K : Type} [Field K] [DecidableEq K], (K → ℕ) → Storage A K → Run (Storage B K)
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : Storage A K} {y : A K}, Rep N A x y → Sim N c b B (run h x) (p.run h y)
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (x : Storage A K),
    Same (run h x) (run g x)

namespace EC

@[macro_inline] def mono {p : Code A B} (e : EC p c a) (hd : c ≤ d) (hb : a ≤ b) :
    EC p d b where
  run := e.run
  ok := fun h _ _ hx => (e.ok h hx).mono hd hb
  same := e.same

@[macro_inline] def arg : EC (Code.arg (A := A)) c 1 where
  run _ x := .step x 4
  ok := fun _ _ _ hx => ⟨hx,rfl,Credit.sm _ _ (show 4 ≤ 16384 by decide)⟩
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def fst : EC (Code.fst (A := A) (B := B)) c 1 where
  run _ x := .step x.1 4
  ok := fun _ _ _ hx => ⟨hx.1,rfl,Credit.sm _ _ (show 4 ≤ 16384 by decide)⟩
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def snd : EC (Code.snd (A := A) (B := B)) c 1 where
  run _ x := .step x.2 4
  ok := fun _ _ _ hx => ⟨hx.2,rfl,Credit.sm _ _ (show 4 ≤ 16384 by decide)⟩
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def seq {p : Code A B} {q : Code B C} (e : EC p c a) (f : EC q c b) :
    EC (.seq p q) c (a+b+1) where
  run h x := chain (e.run h x) (f.run h)
  ok := fun h _ _ hx => Sim.chain (e.ok h hx) (f.ok h (e.ok h hx).rep)
  same := fun h g x => Same.chain (e.same h g x) (f.same h g)

@[macro_inline] def pair {p : Code A B} {q : Code A C} (e : EC p c a) (f : EC q c b) :
    EC (.pair p q) c (a+b+1) where
  run h x := join (e.run h x) (f.run h x)
  ok := fun h _ _ hx => Sim.join (e.ok h hx) (f.ok h hx)
  same := fun h g x => Same.join (e.same h g x) (f.same h g x)

@[macro_inline] def keep {p : Code A B} {q : Code (Both A B) C} (e : EC p c a) (f : EC q c b) :
    EC (.keep p q) c (a+b+1) where
  run h x := chain (e.run h x) (fun v => f.run h (x,v))
  ok := fun h _ _ hx => Sim.chain (e.ok h hx)
    (f.ok h ((hx.mono (Nat.le_add_right ..)).pair (e.ok h hx).rep))
  same := fun h g x => Same.chain (e.same h g x) (fun y => f.same h g (x,y))

end EC
end Rank2.Online
