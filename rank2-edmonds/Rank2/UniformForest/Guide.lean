import Rank2.UniformForest.Mission

/-! An always-returning guide selector with a concrete operation
for every prefix test. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


namespace Mission

@[macro_inline] def course (w : Reader z.read c b) (hc : 528 ≤ c)
    (a : Stream (Target m (Fin p))) :
    FF ((Flow.choose z.flag a.items).bind (fun t => .label t.guide)) c 5 :=
  (a.choose (test w) hc).bind (b':=2) (fun t => FF'.label (view:=id) t.guide)


@[noinline,nospecialize] def send (g : Guard (Sample A m (Fin p)))
    (w : Reader g.spec.read c b) (hc : 528 ≤ c) (a : Stream (Target m (Fin p)))
    (h : K → ℕ) (y : Storage A K) :=
  (course w hc a).run h y

@[noinline,nospecialize] def sendEC (g : Guard (Sample A m (Fin p)))
    (w : Reader g.spec.read c b) (hc : 528 ≤ c) (a : Stream (Target m (Fin p))) :
    FF ((Flow.choose g.spec.flag a.items).bind (fun t => .label t.guide)) c 5 where
  run h y := send g w hc a h y
  ok := (course w hc a).ok
  same := (course w hc a).same

@[macro_inline] def probe (w : Reader z.read c b) (hc : 528 ≤ c)
    (a : Stream (Target m (Fin p))) :
    FF ((Flow.choose z.flag a.items).bind (fun t => .label t.guide)) c 5 :=
  Guard.call (P:=fun z : Sample A m (Fin p) =>
    Reader z.read c b → 528 ≤ c → ∀ a : Stream (Target m (Fin p)),
      FF ((Flow.choose z.flag a.items).bind (fun t => .label t.guide)) c 5)
    sendEC z w hc a

theorem trivial : (Option.map (id : Guide m (Fin p) → Guide m (Fin p))) = id := by
  funext x
  cases x <;> rfl

@[macro_inline] def erase {s : Select A (Reply m p)}
    (t : Marks s (Option.map id) c b) : Marks s id c b where
  run := t.run
  ok := by
    intro K _ _ N h x y hx
    have he := t.ok h hx
    simpa only [trivial] using he
  same := t.same

@[macro_inline] def raw (w : Reader z.read c b) (hc : 528 ≤ c)
    (a : Mission m p) : Marks (spec z a) id c 6 := by
  cases a with
  | done r => exact Marks.atom r rfl (by decide)
  | single r =>
    have t := attempted (FF'.label (A:=A) (c:=c) (view:=id) r)
    exact (erase t).pad (by decide)
  | seek s =>
    have t := attempted (probe w hc s)
    exact (erase t)


@[macro_inline] def fire (w : Reader z.read c b) (hc : 528 ≤ c) (a : Mission m p)
    (h : K → ℕ) (y : Storage A K) :=
  match a with
  | .done r => Run.step r 32
  | .single r => (attempted (FF'.label (A:=A) (c:=c) (view:=id) r)).run h y
  | .seek s => (attempted (probe w hc s)).run h y

theorem fire_eq (w : Reader z.read c b) (hc : 528 ≤ c) (a : Mission m p)
    (h : K → ℕ) (y : Storage A K) :
    fire w hc a h y = (raw w hc a).run h y := by
  cases a <;> simp only [fire,raw,Marks.pad,Marks.atom,erase]

@[macro_inline] def run (w : Reader z.read c b) (hc : 528 ≤ c)
    (a : Mission m p) : Marks (spec z a) id c 6 where
  run h y := fire w hc a h y
  ok := by
    intro K _ _ N h x y hx
    rw [fire_eq]
    exact (raw w hc a).ok h hx
  same := by
    intro K _ _ h g y
    rw [fire_eq,fire_eq]
    exact (raw w hc a).same h g y

end Mission
end Queue
end Rank2.UniformForest


