import GMP.Queries.Posts.Private

/-!
# All short-regime interruption rules

The remaining incidence hypotheses concern one pair of columns
at a time. None of the hypotheses refers to the execution or
iteration count of the panel driver.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {D : Control f} {A : Extras f} {U : OpenAt R}
  {B : Board (Fin n)} {L : Short.Guide B} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing} {q : Request} {v : Fin n → Bit}
  {p p' : Short.Issue → Prop}

inductive Mode (x : Date π) (u : Front (Fin n)) (read : Decode R Y) (U : OpenAt R)
    (L : Short.Guide B) (i j : Fin n) : ℕ × ℕ → Prop where
  | single (e : i = j) (h : OneSearch x u read U L i i 0) : Mode x u read U L i j (0,0)
  | privateOne (e : i = j) (h : BasicAccess x u read B i i 3 free (B.A i)) :
      Mode x u read U L i j (1,1)
  | both (r : u.Request i j) (h : TwoSearch x u read U L i j) :
      Mode x u read U L i j (0,0)
  | privatePair (r : u.Request i j) (a : Entrance x u read B j i) (b : Entrance x u read B i j) :
      Mode x u read U L i j (1,1)
  | forward (flag : Bool) (r : u.Request i j) (h : Mixed x u read U L i j flag) :
      Mode x u read U L i j ((if flag then 2 else 0),1)
  | backward (flag : Bool) (r : u.Request i j) (h : Mixed x u read U L j i flag) :
      Mode x u read U L i j (1,(if flag then 2 else 0))

theorem Mode.shape {tag : ℕ × ℕ} (h : Mode x u D.read U L i j tag) :
    Short.Shape (x.account D U u) L u i j π.price (π.service D).directory (π.tools D A) tag := by
  cases h with
  | single e t => exact .one e t.once
  | privateOne e t => exact .hidden e t.light
  | both r t => exact .regular r t.use
  | privatePair r a b => exact .privatePair r ⟨a.inside.light,b.inside.light,a.saved,b.saved⟩
  | forward flag r t => exact .forward flag r t.use
  | backward flag r t => exact .backward flag r t.use

structure ShortTests (x : Date π) (D : Control f) (A : Extras f) (U : OpenAt R)
    (height : ℕ) (L : Short.Guide B) : Prop where
  levels : π.level = B.level
  repairs : Repairs x A U height L
  even : ∀ u, x.base.Refines u → B.Accurate u → ∀ i j, B.Reach i j → u.Request i j →
    0 < B.level i → (B.level i-1)%2 = 0 → Classified x u D B i j
  unary : ∀ u, x.base.Refines u → B.Accurate u → ∀ i, L.ordinary i → u.keep i = true →
    0 < B.level i → (B.level i-1)%2 = 0 → BasicAccess x u D.read B i i 0 free (B.A i)
  odd : ∀ u, x.base.Refines u → B.Accurate u → ∀ i j, Short.Ready L u i j → 0 < B.level i →
    (B.level i-1)%2 ≠ 0 → ∀ y, x.config y →
    ∃ tag, Reads A.kind y (keys B i j) tag π.price ∧ Mode x u D.read U L i j tag

noncomputable def ShortTests.rules {height : ℕ} (h : ShortTests x D A U height L) :
    Short.Rules (π.service D) L (x.short D height) (π.tools D A) where
  levels := h.levels
  spare := spare π
  unresolved := pending U
  price := π.price
  initial := fun _ _ v => Good.bound v
  discard := by
    intro u s v i k
    exact (Good.erase v k (π.level i)).2.1.le
  unite := by
    intro u s v i j r _
    exact (Good.join v r (π.level i)).2.1.le
  exactPair := by
    intro u s v acc i j reach req pos even
    obtain ⟨_,_,_,t⟩ := Good.unpack v
    exact (h.even _ t.lower acc _ _ reach req pos even).exact v acc reach req _
  exactOne := by
    intro u acc i ord keep pos even s v
    obtain ⟨_,_,_,t⟩ := Good.unpack v
    exact (h.unary _ t.lower acc _ ord keep pos even).light (D := D) (U := U) s v
  query := by
    intro u s v acc i j ready pos odd
    obtain ⟨_,_,_,t⟩ := Good.unpack v
    obtain ⟨tag,read,mode⟩ := h.odd u t.lower acc i j ready pos odd _ t.env
    obtain ⟨eq,cost⟩ := t.call read
    have fixed : ((π.tools D A).kind.run (s,keys B i j)).1 = (s,tag) := eq
    refine ⟨charge (D := D) (U := U) v (congrArg Prod.fst fixed) cost,?_⟩
    rw [fixed]
    exact mode.shape
  repair := by
    intro u s v t pending justified
    exact h.repairs.run v pending justified

end GMP.Queries.Posts
