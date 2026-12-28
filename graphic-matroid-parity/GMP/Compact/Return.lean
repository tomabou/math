import GMP.Compact.Program
import GMP.Compact.Selection

/-! # Detecting hits and keeping the label map on a miss -/

namespace GMP.Compact

open Execution Reduction.ArrayCode

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def packed := (pack.eval (GMP.encode G)).1

private theorem plan_result {X Y : Type} {q : X → Cost.Run Y}
    (p : Flat.Plan (ZMod 2) q) (x : X) (P : Y → Prop)
    (ok : P (q x).1) : P (p.code.eval x).1 :=
  (congrArg P (congrArg Prod.fst (p.correct x))).mpr ok

private theorem test_result {X : Type} {q : X → Cost.Run Bool}
    (p : Flat.Formula (ZMod 2) q) (x : X) {b : Bool} {t : ℕ}
    (eq : q x = (b,t)) : (p.term.eval x).1 = b :=
  congrArg Prod.fst ((p.correct x).trans eq)

theorem packed_spec : Compressed G (packed G) :=
  plan_result Flat.planCompress (Reduction.ArrayCode.encode G)
    (Compressed G) (compress_spec G).1

theorem no_labels :
    (gate.eval (packed G)).1 = decide (G.retained.card = 0) :=
  test_result Flat.planNoSlots (packed G) (noSlots_eq G (packed_spec G))

private theorem gate_result (u : Log Saved) (x : GMP.Input)
    (check : Saved → Log Bool) (zero : Saved → Log Shortcut.Answer)
    (inspect : GMP.Input → Log Shortcut.Outcome)
    (k : ℕ) (g : (check u.1).1 = decide (k = 0)) (graph : u.1.2 = x) :
    (join u (fun z => choose (check z)
      (fun _ => post (zero z) Sum.inl)
      (fun _ => suspend back z.1 (inspect z.2)))).1 =
      if k = 0 then .inl (zero u.1).1 else
        (suspend back u.1.1 (inspect x)).1 := by
  rw [join,choose]
  simp only [g,graph,decide_eq_true_eq]
  split <;> rfl

theorem decision :
    (probe L (GMP.encode G)).1 =
      if G.retained.card = 0 then .inl (blank (packed G)).1 else
        (suspend back (packed G).1 (innerLog L G)).1 :=
  gate_result (pack.eval (GMP.encode G)) (GMP.encode G.pack.reduced)
    gate.eval blank (Shortcut.probe (Shortcut.tests L)) G.retained.card
    (no_labels G) (packed_spec G).graph

private theorem exit_log {r : Log Result} {a : Shortcut.Answer}
    (eq : r.1 = .inl a) : ∃ z : Log Shortcut.Answer, r = (.inl z.1,z.2) :=
  ⟨(a,r.2),Prod.ext eq rfl⟩

private theorem left_iff (ids : Array ℕ) (r : Log Shortcut.Outcome) :
    (∃ a, (suspend back ids r).1 = .inl a) ↔ ∃ b, r.1 = .inl b := by
  rcases r with ⟨a | y,es⟩
  · exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  · constructor <;> rintro ⟨_,h⟩ <;> contradiction

theorem returns (ok : Ready L G) :
    ∃ z : Log Shortcut.Answer, probe L (GMP.encode G) = (.inl z.1,z.2) := by
  suffices ∃ a, (probe L (GMP.encode G)).1 = .inl a by
    obtain ⟨_,h⟩ := this
    exact exit_log h
  rw [decision]
  split
  · exact ⟨_,rfl⟩
  next h => exact (left_iff _ _).mpr (ok (Nat.pos_of_ne_zero h))

theorem ready {a : Shortcut.Answer} (h : (probe L (GMP.encode G)).1 = .inl a) :
    Ready L G := by
  intro pos
  rw [decision,ite_eq_right pos.ne'] at h
  exact (left_iff _ _).mp ⟨a,h⟩

private theorem exhausted {u v : ℕ} (H : Instance (Fin u) (Fin v)) (limit : ℕ)
    (fs : List Shortcut.Check) (x z : Saved) (r : Log Shortcut.Outcome)
    (front : Log Result) (zero : Shortcut.Answer)
    (graph : x.2 = GMP.encode H) (admissible : ∀ f ∈ fs, Shortcut.Admissible f)
    (hr : r = Shortcut.probe fs (GMP.encode H))
    (see : front.1 = if v = 0 then .inl zero else (suspend back x.1 r).1)
    (small : v ≤ limit → ∃ a : Log Shortcut.Answer, front = (.inl a.1,a.2))
    (miss : front.1 = .inr z) :
    limit < v ∧ z = x ∧ ∀ f ∈ fs, (f.eval (GMP.encode H)).1.2 = false := by
  have long : limit < v := by
    apply lt_of_not_ge
    intro short
    obtain ⟨a,h⟩ := small short
    rw [h] at miss
    contradiction
  rw [see,ite_eq_right ((Nat.zero_le limit).trans_lt long).ne'] at miss
  have ok := Shortcut.result H admissible
  rw [← hr] at ok
  rcases r with ⟨a | y,es⟩
  · contradiction
  have eq : z = (x.1,y) := (Sum.inr.inj miss).symm
  exact ⟨long,eq.trans (Prod.ext rfl (ok.1.trans graph.symm)),ok.2⟩

theorem remaining {z : Saved} (miss : (probe L (GMP.encode G)).1 = .inr z) :
    L < G.retained.card ∧ z = packed G ∧
      ∀ f ∈ Shortcut.tests L, (f.eval (GMP.encode G.pack.reduced)).1.2 = false :=
  exhausted G.pack.reduced L (Shortcut.tests L) (packed G) z (innerLog L G)
    (probe L (GMP.encode G)) (blank (packed G)).1 (packed_spec G).graph
    (Shortcut.tests_ok L) rfl
    (decision L G) (fun h => returns L G (ready_small L G h)) miss

end GMP.Compact
