import GMP.Queries.Ranks.Cells

/-!
# Obligations of a geometric coordinate system

Past cuts are needed at the instant of rebuilding only in the
upper family. There the launch code reserves the full rectangle
of old cuts. The row procedure remains independent of the query,
also on inactive inputs.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}
open Schedule (Picture ViewAt Relevant packet atOpen)
open Port (result)
variable {e g : ℕ} {u u' : V} {y : E} {s : Frame} {i j : ℕ}
  {x : Item R} {D : Schedule.Packet} {r : Request} {P : Item R → Prop}
  {p : Port R E v.d b} {q : Picture R V v} {value : Item R → Bit} {z z' : Env E}
  {f : R → Bit}

def Past (p : Port R E v.d b) (q : Picture R V v) (s : Frame)
    (L h : ℕ) (u : V) (y : E) :=
  (∀ i < s.T, ∀ c < s.C, ∀ j < s.k,
    (p.mark (y,0,i,c,j)).1.1 = y ∧ (p.mark (y,0,i,c,j)).2 ≤ p.rate h ∧
    (p.mark (y,0,i,c,j)).1.2 < L) ∧
    ∀ c x, q.cuts u 0 c x → c < s.C ∧
      ∃ i < s.T, ∃ j < s.k, (p.mark (y,0,i,c,j)).1.2 = x

structure Ready (p : Port R E v.d b) (q : Picture R V v) (s : Frame)
    (L h t : ℕ) (u : V) (y : E) (P : Item R → Prop) : Prop where
  view : ∀ i, Relevant v i t → ViewAt q u i s.C L P
  row : ∀ x, result (p.row (y,atOpen v t,x)) y (q.label u (atOpen v t) x) (p.rate h)
  past : v = .upper → Past p q s L h u y
  clear : v ≠ .upper → ∀ c x, ¬ q.cuts u t c x

structure Sent (p : Port R E v.d b) (q : Picture R V v) (s : Frame)
    (h t : ℕ) (u u' : V) (y : E) : Prop where
  fixed : ∀ i, Relevant v i t → q.seed u' i = q.seed u i
  cost : ∀ i, Relevant v i t → ∀ c < s.C, ∀ j < s.D v,
    (p.mark (y,i,t,c,j)).1.1 = y ∧ (p.mark (y,i,t,c,j)).2 ≤ p.rate h
  cover : ∀ i, Relevant v i t → ∀ c x, q.cuts u' i c x → q.cuts u i c x ∨
    (c < s.C ∧ ∃ j < s.D v, (p.mark (y,i,t,c,j)).1.2 = x)

def Reply (p : Port R E v.d b) (q : Picture R V v) (L h t : ℕ)
    (u : V) (y : E) (c : ℕ) (r : Request) (P : Item R → Prop) (f : R → Bit) :=
  ∀ i, Relevant v i t → ∃ w,
    result (p.col (y,i,c,r)) y w (p.rate h) ∧ Channels.Small h b (c,w) ∧
    Lift (q.cuts u i) c L (q.items u i c) (tokens b w) P f

theorem Reply.actual (e : Reply p q L h t u y c r P f) (a : Ready p q s L h t u y P)
    (ne : v ≠ .upper) :
    ∃ w, result (p.col (y,t,c,r)) y w (p.rate h) ∧
    ∀ i, P (c,i) → f i = contacts (q.items u t c i) (tokens b w) := by
  have rel : Relevant v t t := ⟨le_rfl,fun k => (ne k).elim⟩
  obtain ⟨w,eq,_,g,flat,hit⟩ := e t rel
  have same : ∀ i < L, ∀ j < L, g i = g j :=
    fun i hi j hj => flat _ hi _ hj (fun k hk => (a.clear ne _ _ hk).elim)
  refine ⟨w,eq,?_⟩
  intro i hi
  rw [hit _ hi,Picture.items,Schedule.constant_sum same _ ((a.view t rel).bound (c,i) hi).2,
    add_zero]

theorem Reply.read (e : Reply p q L h t u y c r P f) (a : Ready p q s L h t u y P)
    (ne : v ≠ .upper) :
    Stack.Evaluates p.reader (pack D t c r y) P (Only c f) (p.fee h) := by
  obtain ⟨w,g,hit⟩ := e.actual a ne
  rintro ⟨d,i⟩ hi
  by_cases eq : c = d
  · subst d
    have row := a.row (c,i)
    rw [Schedule.opened ne] at row
    obtain ⟨z,ans,cost⟩ := Port.direct_result (D := D) (x := (c,i)) (f := f) row g (hit _ hi)
    have yes : (Cost.eq (pack D t c r y).1 c).1 = true := by simp [pack,Cost.eq]
    simp only [Port.reader,branch,yes,↓reduceIte,z,Only,ans]
    change True ∧ True ∧ 1+(_+1) ≤ _
    exact ⟨trivial,trivial,by omega⟩
  · simp [Port.reader,branch,Cost.eq,pack,eq,Only,Ne.symm eq,ret,Port.fee]

end GMP.Queries.Ranks
