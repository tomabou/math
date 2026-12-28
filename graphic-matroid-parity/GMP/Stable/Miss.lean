import GMP.Compact.Return
import GMP.Stable.Price

/-!
# Exact operation counts at suspension and resumption

The observed prefix ends before invoking the general continuation.
On return the assignment that supplies its answer to the lift belongs
to the remaining computation. The split can also be read off directly
from the ordered event lists.
-/

namespace GMP.Compact

open Execution Reduction.ArrayCode Reduction.ArrayCode.Exact

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m)) {z : Saved}

private theorem plan_length {X Y : Type} {q : X → Cost.Run Y}
    (r : Flat.Plan (ZMod 2) q) (x : X) : (r.code.eval x).2.length = (q x).2 :=
  congrArg Prod.snd (r.correct x)

private theorem formula_length {X Y : Type} {q : X → Cost.Run Y}
    (r : Flat.Formula (ZMod 2) q) (x : X) : (r.term.eval x).2.length = (q x).2 :=
  congrArg Prod.snd (r.correct x)

theorem pack_price :
    (pack.eval (GMP.encode G)).2.length =
      106 + 59*n + 504*m + 101*G.retained.card + 6*G.active.card :=
  (plan_length Flat.planCompress (Reduction.ArrayCode.encode G)).trans (compress_price G)

theorem gate_price : (gate.eval (packed G)).2.length = 3 :=
  (formula_length Flat.planNoSlots (packed G)).trans
    (congrArg Prod.snd (noSlots_eq G (packed_spec G)))

private theorem misses (ids : Array ℕ) (r : Log Shortcut.Outcome)
    (h : (suspend back ids r).1 = .inr z) :
    (suspend back ids r).2 = r.2 := by
  rcases r with ⟨a | y,es⟩
  · contradiction
  rfl

private theorem gate_events (u : Log Saved) (x : GMP.Input)
    (check : Saved → Log Bool) (zero : Saved → Log Shortcut.Answer)
    (inspect : GMP.Input → Log Shortcut.Outcome) (hx : u.1.2 = x) :
    let r := join u (fun v => choose (check v)
      (fun _ => post (zero v) Sum.inl)
      (fun _ => suspend back v.1 (inspect v.2)))
    r.1 = .inr z → r.2 = u.2 ++ .assign ::
      ((check u.1).2 ++ .guard :: (inspect x).2) := by
  intro r h
  cases c : (check u.1).1
  · simp only [r,join,choose,c,Bool.false_eq_true,ite_false,hx] at h ⊢
    rw [misses _ _ h]
  · simp only [r,join,choose,c,ite_true,post] at h
    contradiction

theorem miss_trace (miss : (probe L (GMP.encode G)).1 = .inr z) :
    (probe L (GMP.encode G)).2 = (pack.eval (GMP.encode G)).2 ++ .assign ::
      ((gate.eval (packed G)).2 ++ .guard :: (innerLog L G).2) :=
  gate_events (z := z) (pack.eval (GMP.encode G)) (GMP.encode G.pack.reduced) gate.eval blank
    (Shortcut.probe (Shortcut.tests L)) (packed_spec G).graph miss

theorem miss_price (miss : (probe L (GMP.encode G)).1 = .inr z) :
    (probe L (GMP.encode G)).2.length =
      111 + 59*n + 504*m + 101*G.retained.card + 6*G.active.card + insideCost L G := by
  have hk : 0 < G.retained.card := (Nat.zero_le L).trans_lt (remaining L G miss).1
  rw [miss_trace L G miss,insideCost,ite_eq_right hk.ne']
  simp only [List.length_append,List.length_cons,gate_price,pack_price]
  omega

theorem back_spec (ids : Array ℕ) (a : Shortcut.Answer) :
    erase (back ids a) = Cost.bind (importBits a) (fun bits =>
      Cost.bind (liftMask (ids,bits)) exportBits) := by
  simp only [back,erase_join,convert,lift,out,Flat.Plan.correct]

theorem back_price (ids : Array ℕ) (a : Shortcut.Answer) :
    (back ids a).2.length =
      19 + 13*ids.size + 15*a.size + 3*(GMP.decode a.size a).card := by
  have h := (import_spec (a := a) (m := a.size) rfl).1
  obtain ⟨sz,c⟩ := lift_price ids h
  change (erase (back ids a)).2 = _
  rw [back_spec]
  simp only [Cost.bind,import_price,c,export_price,sz]
  omega

private theorem restart (r : Log Result) (p : GraphicCode) (x : Saved) (y : GMP.Input)
    (h : r.1 = .inr x) (hy : x.2 = y) :
    let a := p.eval y
    resume back p r =
      ((back x.1 a.1).1,r.2 ++ (a.2 ++ .assign :: (back x.1 a.1).2)) := by
  rw [resume,h]
  subst y
  rfl

theorem resume_trace (miss : (probe L (GMP.encode G)).1 = .inr z) (p : GraphicCode) :
    let a := p.eval (GMP.encode G.pack.reduced)
    (algorithm L p).eval (GMP.encode G) =
      ((back (packed G).1 a.1).1,
       (probe L (GMP.encode G)).2 ++ (a.2 ++ .assign :: (back (packed G).1 a.1).2)) :=
  (execution L p (GMP.encode G)).trans
    (restart _ p (packed G) (GMP.encode G.pack.reduced)
      (miss.trans (congrArg Sum.inr (remaining L G miss).2.1)) (packed_spec G).graph)

private theorem restore (x : Saved) (hx : Compressed G x)
    (a : Log Shortcut.Answer) (es : List Event) (b : Log Shortcut.Answer)
    (hb : b = ((back x.1 a.1).1,es ++ (a.2 ++ .assign :: (back x.1 a.1).2)))
    (size : a.1.size = G.retained.card) :
    let q := GMP.decode G.retained.card a.1
    b.1 = GMP.mask (G.pack.lift q) ∧
    b.2.length = es.length + a.2.length +
      (20 + 13*m + 15*G.retained.card + 3*q.card) := by
  subst b
  constructor
  · change (erase (back x.1 a.1)).1 = _
    rw [back_spec]
    exact (export_spec (lift_spec G hx (import_spec size).1).1).1
  have same := congrArg (fun k => (GMP.decode k a.1).card) size
  simp only [List.length_append,List.length_cons,back_price,hx.size,size]
  omega

theorem resume_price (miss : (probe L (GMP.encode G)).1 = .inr z) (p : GraphicCode)
    (size : (p.eval (GMP.encode G.pack.reduced)).1.size = G.retained.card) :
    let a := p.eval (GMP.encode G.pack.reduced)
    let q := GMP.decode G.retained.card a.1
    let b := (algorithm L p).eval (GMP.encode G)
    b.1 = GMP.mask (G.pack.lift q) ∧
    b.2.length = (probe L (GMP.encode G)).2.length + a.2.length +
      (20 + 13*m + 15*G.retained.card + 3*q.card) :=
  restore G (packed G) (packed_spec G) (p.eval (GMP.encode G.pack.reduced))
    (probe L (GMP.encode G)).2 ((algorithm L p).eval (GMP.encode G))
    (resume_trace L G miss p) size

end GMP.Compact
