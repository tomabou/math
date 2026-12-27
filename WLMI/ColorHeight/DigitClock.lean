import WLMI.ColorHeight.DigitVisits

/-! # Closing the outer price charge with clocks for the inner commands

The local hypothesis on one warm-start engine has no mention of earlier
digit calls, the length of a tape, or the magnitude of any real input.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV
open Twin (tree Link)
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l b a t i j d : ℕ} {O : Origin K l r}
    {I : Link X X} {J : Link Y Y} {H : Link Z Z}
    {p : Jet K X Y} {f : Jet K Y Z} {x : X}

structure Clocked (C : Machine K) (k t : ℕ) (I : Link X X) (p : Jet K X Y) (x : X) : Prop where
  check : JTrace C k p (I.repr x)
  time : ∀ u, (p.run x u).2 ≤ t

namespace Clocked

theorem ready (h : Clocked C k t I p x) (hb : cost q w t ≤ b) :
    Ready C k q w b I p x :=
  ⟨h.check,fun u => (cost_mono (h.time u)).trans hb⟩

theorem more (h : Clocked C k t I p x) (hb : t ≤ b) :
    Clocked C k b I p x := ⟨h.check,fun u => (h.time u).trans hb⟩

theorem link (L : Laws C) (hp : Twin.Joint C.link I J p p)
    (h : Clocked C k t I p x) (hf : ∀ u, Clocked C k b J f (out p x u)) :
    Clocked C k (t+b+7) I (p.link f) x := by
  refine ⟨JTrace.link L hp h.check (fun u => (hf u).check),?_⟩
  rintro ⟨u,v⟩
  have ha := h.time u
  have hb := (hf u).time v
  unfold out at hb
  rw [Jet.link_run]
  simp only [addCost]
  omega

theorem input {g : X → Y} (c : Build K g a) (x : X)
    (hc : Twin.Program C.link I J c.program c.program)
    (hs : C.safe k (tree c.program) (I.repr x)) (hf : Clocked C k t J f (g x)) :
    Clocked C k (t+a+3) I (f.input c) x := by
  refine ⟨JTrace.input c x hc hs hf.check,?_⟩
  intro u
  rw [Jet.input_run c f x u]
  simp only [addCost]
  have := (c.spec x).2
  have := hf.time u
  omega

theorem carry (h : Clocked C k t I p x) :
    Clocked C k (t+2) I p.carry x := by
  refine ⟨h.check.carry,?_⟩
  intro u
  rw [Jet.carry_run p x u]
  have := h.time u
  omega

theorem post {g : Y → Z} (c : Build K g a)
    (hc : PivotBits.TraceCheck.plain (tree c.program)) (h : Clocked C k t I p x) :
    Clocked C k (t+a) I (p.applyB c) x := by
  refine ⟨fun ξ => C.seq (h.check ξ) (C.free hc),?_⟩
  intro u
  rw [Jet.applyB_run c p x u]
  exact Nat.add_le_add (h.time u) (c.spec _).2

end Clocked

open PivotBits.TraceCheck (plain cat fork)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem places (hn : 0 < n) :
    plain (tree (Copanel.placesCode (K:=K) hn).program) := by
  apply cat rfl
  apply Orders.sort
  rfl

theorem price (hn : 0 < n) :
    plain (tree (Copanel.priceCode (K:=K) hn).program) :=
  cat (fork rfl (cat rfl (places hn))) rfl

theorem further (hn : 0 < n) :
    plain (tree (Copanel.furtherCode (K:=K) (r:=r) hn).program) :=
  fork rfl (fork rfl (fork (cat rfl (price hn)) rfl))

theorem keep {f : X → Y} (c : Build K f a) (hc : plain (tree c.program)) :
    plain (tree (Far.keep (l:=l) c).program) := fork rfl (cat rfl hc)

end WLMI.ThreadBits.Digits
