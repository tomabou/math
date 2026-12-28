import GMP.Time.Search.Pass

/-!
# A transition chain inside the last partial round

The day index is fixed along the chain. No transition crosses a
round boundary. The hit itself performs no transition.
-/

namespace GMP.Search.FinalRound

open GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {n m k j : ℕ} {x y : Node n m}
    {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t u w : State (Node n m) Bit}

inductive Edits (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (k : ℕ)
    (u : State (Node n m) Bit) : State (Node n m) Bit → Prop
  | refl : Edits A s k u u
  | add {t w : State (Node n m) Bit} {x y : Node n m} {d : Plan}
      {xs : List (Node n m)} {live : Node n m → Bool}
      (prev : Edits A s k u t) (ok : valid A s t)
      (act : Action A s t k x y w d xs live) : Edits A s k u w

theorem growing (i : GrowKey)
    (r : (machine A s).Ready (valid A s) k t)
    (first : (Core.lowerGrid A s k).First t i) (prev : Edits A s k u t) :
    Edits A s k u ((Core.lowerGrid A s k).act i t).state := by
  obtain ⟨i,j⟩ := i
  obtain ⟨x,y,p,v,a,b⟩ := first.1
  have core := (bank A s).beforeChart.core _ (ready r.good)
  have space := r.good.2.1.space (bank A s)
  have disc := Physical.Discovery.of_scan core space p v a b
  rw [show (Core.lowerGrid A s k).act (i,j) t = _ from Core.discovery_eq p v a b]
  exact .add prev r.good (.discover disc _)

theorem inspecting (i : JoinKey)
    (r : (machine A s).Grown (valid A s) k t)
    (first : (Core.upperGrid A s k).First t i) (prev : Edits A s k u t) :
    Edits A s k u ((Core.upperGrid A s k).act i t).state := by
  obtain ⟨h,i,j⟩ := i
  obtain ⟨_,_,_,x,y,p,v,hit,sep⟩ := first.1
  rw [show (Core.upperGrid A s k).act (h,i,j) t = _ from Core.inspection_eq p v hit sep]
  split
  · next same =>
    have scan := Core.merge_at r first p v hit sep same
    obtain ⟨f,found⟩ := Core.fork_at scan
    by_cases e : f.left = f.right
    · obtain ⟨_,arm⟩ := (scan.found (bank _ _) found).2 e
      rw [arm.merge found]
      exact .add prev r.good (.insert scan found arm)
    rw [Config.reuse_eq e found]
    exact .add prev r.good (.reuse scan found e)
  exact prev

theorem edits (hs : UMP.Independent A s)
    (r : (machine A s).Ready (valid A s) j u)
    (hit : (machine A s).round j u = .hit t j x y) :
    Edits A s j u t := by
  let L := law hs
  have low := pass (grow_law L j) (Edits A s j u) (fun _ => growing) r .refl
  rw [grow_scan] at low
  have ok := L.lower_spec r
  rw [Model.round] at hit
  cases e : (machine A s).lower j u with
  | hit =>
    rw [e,Result.next] at hit
    rw [e,hit] at low
    exact low
  | done w =>
    rw [e,Result.next] at hit
    rw [e] at ok low
    have high := pass (join_law L j) (Edits A s j u) (fun _ => inspecting) ok low
    rw [join_scan,hit] at high
    exact high

theorem suffix (hs : UMP.Independent A s)
    (done : (Reverse.execute A s (2*m+n) j).1 = .done u)
    (hit : (Reverse.execute A s (2*m+n) k).1 = .hit t j x y) :
    Edits A s j u t := by
  obtain ⟨_,_,v,e,r,b⟩ := before_hit hs hit
  have h := Result.done.inj (e.symm.trans done)
  exact h ▸ edits hs r b

end GMP.Search.FinalRound
