import FastLDMI.Audit.Closures.Stamp
import FastLDMI.Audit.Closures.Update

/-! Three page passes. No enumeration of ambient indices when expanding
a cluster, even if labels themselves fall outside the page. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open Finset LDMI Micro Arms.Dag Control FastLDMI.Steps
noncomputable section
variable {I A : Type} [LinearOrder I] {H U V : Finset I} {l : List I}
  {u v : I → Bool} {x y : Mask I} {a b : Tag I} {k : I}


variable [Fintype I] {o : Order I} (p : I → I) (old buf : I → Bool)

def probe (p : I → I) (a : Mask I) (i : I) : Evaluation Bool :=
  ⟨a.bits (p i),[.fetch,.fetch]⟩

def expand (u : I → Bool) (l : List I) : Evaluation (Mask I) :=
  let t := reset p buf l
  let m := mark p t.value u l
  let z := sweep (probe p m.value) old l
  ⟨⟨z.value,m.value.low⟩,
    [.load,.load,.store,.store,.jump] ++ t.events ++
    [.load,.load,.load,.store,.store,.store,.jump] ++ m.events ++
    [.load,.load,.load,.store,.store,.store,.allocate,.jump] ++ z.events ++
    [.store,.store,.jump]⟩

private theorem sum_le (n a b c : ℕ) (x : a = 1+n*6) (y : b ≤ 3+n*15)
    (z : c ≤ 1+n*(5+2)) : 5+a+7+b+8+c+3 ≤ 28+n*(15+7+6) := by omega

theorem expand_ok (e : l = entries o H) (m : Shows H u U) :
    let a := expand p old buf u l
    let b := Tag.expand o H p U
    Matches H a.value b.value ∧ a.events.length ≤ b.cost := by
  subst l
  have s := supplied o H
  obtain ⟨a,b,c⟩ := mark_ok p (reset p buf (entries o H)).value (u:=u) (U:=U)
    (l:=entries o H) fun i h => m i ((s.1 i).mp h)
  refine ⟨⟨?_,b⟩,?_⟩
  · intro i h
    have t := (s.1 i).mpr h
    simp only [expand,sweep_cell _ _ i t,probe,a,reset_cell _ _ i t,
      Bool.false_eq_true,or_false,Tag.expand,mem_filter,h,true_and]
  simp only [expand,List.length_append,List.length_cons,List.length_nil]
  have g := sum_le _ _ _ _ (reset_time p buf (entries o H)) c
    (sweep_le (probe p (mark p (reset p buf (entries o H)).value u (entries o H)).value) old (fun _ => le_rfl) (entries o H))
  rw [s.2] at g
  exact g

def cover (u : I → Bool) (l : List I) (out : I → I) : Evaluation (I → I) :=
  let m := expand p old buf u l
  let a := update p out m.value l
  ⟨a.value,[.load,.load,.load,.load,.store,.store,.store,.store,.jump] ++
    m.events ++ [.load,.load,.load,.store,.store,.store,.jump] ++ a.events ++
    [.store,.jump]⟩

theorem cover_ok (e : l = entries o H) (m : Shows H u U) (out : I → I) :
    let a := cover p old buf u l out
    let b := Tag.cover o H p U
    (∀ i ∈ H, a.value i = b.value i) ∧ (∀ i ∉ H, a.value i = out i) ∧
       a.events.length ≤ b.cost := by
  obtain ⟨a,b⟩ := expand_ok p old buf e m
  obtain ⟨t,r,c⟩ := update_ok (e.symm ▸ supplied o H) a p out
  refine ⟨t,r,?_⟩
  simp only [cover,Tag.cover,List.length_append,List.length_cons,List.length_nil]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (show 9 ≤ callWith 4 by decide) b) (show 7 ≤ callWith 3 by decide))
    c) (show 2 ≤ produce 1 by decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
