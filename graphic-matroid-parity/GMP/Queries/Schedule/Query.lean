import GMP.Queries.Schedule.Open

/-!
# The answer and the uniform bound for every depth
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Guide Item Tuple Entry Cuts Request Within tokens)
open Keys (Bit)

variable {R V Z : Type} {v : Kind} {b L h M a t m : ℕ} {s : Frame}
  {q : Picture R V v} {r : Routines R Z v.d b} {p : Protocol V (Item R) Z}
  {u : V} {z : Z} {P : Item R → Prop} {value : Item R → Bit}

theorem CheckedAt.queries (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (x : p.query u z P value) (j : ℕ) :
    let g := q.guide s L j p.date u
    let y := r.level v j
    let c := cap h (r.rate h)
    (y.key z).1.1 = z ∧ (y.key z).2 ≤ c ∧
    g.answers P value (fun a => Anchor.score (v.d+1) b h a (y.key z).1.2) ∧
    Stack.Evaluates y.reader z P value c := by
  obtain ⟨active,ev,ans⟩ := e.query x
  have pick := selected v (s.W v j) (p.date u)
  obtain ⟨y,f,out,work,small,rfl,lift⟩ := ans _ pick
  obtain ⟨key,cost⟩ := (e.seen n active).ask out work
  have g := e.view active _ pick
  refine ⟨congrArg Prod.fst key,cost,?_,?_⟩
  · simp only [Routines.level,key]
    exact lift.answers small (g.recall n _)
  · intro i ok
    exact ⟨(ev i ok).1,(ev i ok).2.1,(ev i ok).2.2.trans (le_cap _ _)⟩

theorem CheckedAt.conditions (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (fit : m ≤ M) (j : ℕ) :
    Conditions (r.level v j) p (s.layout v (s.W v j) m h) (q.guide s L j p.date)
      a s.k (s.D v) (cap h (r.rate h)) := by
  refine ⟨s.posF,n.nodes v j,?_,fun _ => ⟨rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · exact fun x => ⟨((e.seen n x).header v j m).fields,
      ((e.seen n x).header v j m).cost.trans (fee_cap _ _)⟩
  · exact fun x => e.opening n x fit j
  · exact fun _ => bounded (s.nested v j).child (s.future v _) _ _
  · exact fun x => e.queries n x j
  · intro u u' z z' P x
    obtain ⟨a,b⟩ := (e.seen n (p.after x).2.1).boundary v j
    exact ⟨a,b.trans (fee_cap _ _),(e.shift x).1,(e.shift x).2.trans (le_cap _ _)⟩
  · exact fun x => e.advance_one n x j

theorem CheckedAt.family {w : ℕ → ℕ} (e : CheckedAt r q p s L h)
    (n : Parameters s L h M a) (pr : Works R a v.d b w) (j : ℕ) :
    Good (family r pr s.k) p s h M j :=
  ⟨n.pos,fun i _ _ _ fit => ⟨q.guide s L i p.date,e.conditions n fit i⟩⟩

end GMP.Queries.Schedule
