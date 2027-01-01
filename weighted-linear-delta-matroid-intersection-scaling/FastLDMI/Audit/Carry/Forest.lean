import FastLDMI.Audit.Carry.Tape
import FastLDMI.Audit.Carry.Leaves

/-! # Each mounted digit and every warm-start read in the controller forest -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 44000

open Envelope Reduction Reduction.Physical
variable {K : Type} [Field K] [DecidableEq K] {m n x y : ℕ}
variable {p : Global.Bank m (labels n x y) K} {h : 0 < m}
    {G : Cargo (Tips m (labels n x y)) (Fin (labels n x y)) K → Prop}

def Last (G : Cargo (Tips m (labels n x y)) (Fin (labels n x y)) K → Prop)
    (u : Reply m (labels n x y) (Raw.Page m (labels n x y) K)) :=
  Safe G u.2.raw

theorem supplies (w : Policies G p.high) :
    Digits.Supplies (Last (m:=m) (n:=n) (x:=x) (y:=y) G) (calls (Raw.package (K:=K) (m:=m) n x y h p)) where
  first := by
    intro a u t e
    exact answer (p:=p) (G:=G) w (h:=h) (src:=.first a) (u:=u) (k:=t) e
  next := by
    intro a u t _ e
    exact answer (p:=p) (G:=G) w (h:=h) (src:=.next a) (u:=u) (k:=t) e

theorem expanded (w : Policies G p.high) (a : Expanded (Raw.package (K:=K) (m:=m) n x y h p))
    (e : Digits.Accepted (Last (m:=m) (n:=n) (x:=x) (y:=y) G) (collapse a)) :
    ∀ c ∈ bottoms a, Good G (Console.step (n:=n) (x:=x) (y:=y) (h:=h) (k:=p) c) := by
  cases a with
  | reduction | scaling =>
    intro c b
    obtain rfl := List.mem_singleton.mp b
    exact True.intro
  | first u d =>
    intro c b
    obtain ⟨v,pv,rfl⟩ := List.mem_map.mp b
    exact leaves (p:=p) (G:=G) w (h:=h) (src:=.first u) d trivial v pv
  | next u d =>
    intro c b
    obtain ⟨v,pv,rfl⟩ := List.mem_map.mp b
    exact leaves (p:=p) (G:=G) w (h:=h) (src:=.next u) d e v pv

theorem activities (w : Policies G p.high)
    {J : IntegerInput n x y K} {s : LDMI.Result n x y}
    {f : Forest (Raw.package (K:=K) (m:=m) n x y h p)}
    (a : Whole.outer (Raw.package (K:=K) (m:=m) n x y h p) J s (CallTree.forget f)) :
    ∀ u ∈ Console.activities (n:=n) (x:=x) (y:=y) (h:=h) (k:=p) f, Good G u := by
  have t := Digits.complete (v:=Raw.package (K:=K) (m:=m) n x y h p) (supplies (n:=n) (x:=x) (y:=y) (h:=h) (p:=p) w) a
  intro u e
  obtain ⟨c,v,rfl⟩ := List.mem_map.mp e
  obtain ⟨b,q,j⟩ := List.mem_flatMap.mp v
  have hb : collapse b ∈ CallTree.forget f := List.mem_map.mpr ⟨b,q,rfl⟩
  exact expanded (n:=n) (x:=x) (y:=y) (h:=h) (p:=p) w b (t (collapse b) hb) c j


end
end FastLDMI.Audit.Carry
