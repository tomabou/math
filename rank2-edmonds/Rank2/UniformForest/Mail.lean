import Rank2.UniformForest.Next

/-! An arriving internal obstruction takes precedence over any pending
external test. Otherwise retain the previous stamp on untouched roots. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}
variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}

structure Mail (m p : ℕ) where
  seals : Reports m p
  tests : Vector (Option (StripTest m p × Fin p × Fin p)) m

namespace Mail

variable {g : J.Columns} {r : Mail m p}

structure Sent (r : Mail m p) (g : J.Columns) : Prop where
  seals : ∀ i : ↥J.inner, OrBlank (some (J.proofAt i)) (r.seals.get (atRoot Y i.val))
  unsealed : ∀ i ∉ J.inner, r.seals.get (atRoot Y i) = none
  tests : ∀ i : ↥J.outer, r.tests.get (atRoot Y i.val) = some (J.test i,g i)
  quiet : ∀ i ∉ J.outer, r.tests.get (atRoot Y i) = none

def change (r : Mail m p) (e : Notes m p) (v : Fin m) : Note m p :=
  match r.seals.get v with
  | some y => .inner y
  | none =>
    match r.tests.get v with
    | none => e.get v
    | some (t,c,d) => .outer t.i t.j c d t.mode

def frozen (r : Mail m p) (v : Fin m) := (r.seals.get v).isSome

theorem changed (he : Coded (Y:=Y) Y.stamp e) (hg : r.Sent g) (hc : J.Proper)
    (i : Y.nodes) :
    Matches (J.post hc g i) (r.change e (atRoot Y i)) := by
  classical
  unfold Journal.post change
  by_cases hi : i ∈ J.inner
  · obtain ⟨v,hv,h⟩ := hg.seals ⟨i,hi⟩
    rw [dite_eq_left hi,hv]
    exact ⟨v,rfl,h⟩
  rw [dite_eq_right hi,hg.unsealed i hi]
  by_cases ht : i ∈ J.outer
  · rw [dite_eq_left ht,hg.tests ⟨i,ht⟩]
    rfl
  rw [dite_eq_right ht,hg.quiet i ht]
  exact he i

theorem frozen_eq (hg : r.Sent g) (i : Y.nodes) :
    r.frozen (atRoot Y i) = J.frozen i := by
  classical
  by_cases hi : i ∈ J.inner
  · obtain ⟨v,hv,_⟩ := hg.seals ⟨i,hi⟩
    rw [frozen,hv,Journal.frozen,decide_eq_true hi]
    rfl
  rw [frozen,hg.unsealed i hi,Journal.frozen,decide_eq_false hi]
  rfl

def post (r : Mail m p) (e : Notes m p) : Run (Notes m p × Bits m) :=
  pass (fill fun v => .step (r.change e v) 48) fun s =>
  pass (fill fun v => .step (r.frozen v) 16) fun b =>
    .step (s,b) 6

theorem post_ok (he : Coded (Y:=Y) Y.stamp e) (hg : r.Sent g) (hc : J.Proper) :
    Post (r.post e) (128*(m+1)) 0
      (fun t => Coded (J.post hc g) t.1 ∧ Named Y J.frozen t.2) := by
  have h₁ := fill_ok (f:=fun v => Run.step (r.change e v) 48)
    (w:=48) (b:=0) (P:=fun v t => t=r.change e v)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h₂ := fill_ok (f:=fun v => Run.step (r.frozen v) 16)
    (w:=16) (b:=0) (P:=fun v t => t=r.frozen v)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_,max_le h₁.peak (max_le h₂.peak le_rfl)⟩
  · exact (h₁.val _).symm ▸ changed he hg hc i
  · exact (h₂.val _).trans (frozen_eq hg i)
  · have hw := h₁.work
    have hv := h₂.work
    simp only [post,pass,Run.step,fillW] at hw hv ⊢
    omega

end Mail

end Rank2.UniformForest
