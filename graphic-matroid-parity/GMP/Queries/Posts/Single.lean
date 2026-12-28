import GMP.Queries.Posts.Auxiliary

/-!
# Searches on single columns and their sum

The condition on a false hit only uses an implication. Its premise
is verified later, by a descent from the current row or a pair of
rows. The implication concerns the original state of the call.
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

def oneHit (L : Short.Guide B) (u : Front (Fin n)) (i j : Fin n) (sel : ℕ) : Condition n :=
  fun p a w => w.1 = (lookup B u i j).report a ∧
    ((lookup B u i j).column sel a = 0 → Short.Obstacle L u p i j a sel)

def sumHit (L : Short.Guide B) (u : Front (Fin n)) (i j : Fin n) : Condition n :=
  fun p a w => w.1 = (lookup B u i j).report a ∧
    (B.A i a = 0 → B.A j a = 0 → Short.Obstacle L u p i j a (if w.2.1 then 0 else 1)) ∧
    (B.A i a ≠ 0 → B.A j a ≠ 0 → Short.Twin L u p i j a)

theorem one_mono : MonotoneAt (oneHit L u i j sel) := by
  intro p p' carry a w h
  exact ⟨h.1,fun z => (h.2 z).mono carry⟩

theorem sum_mono : MonotoneAt (sumHit L u i j) := by
  intro p p' carry a w h
  refine ⟨h.1,fun l r => (h.2.1 l r).mono carry,?_⟩
  intro l r
  have b := h.2.2 l r
  exact ⟨b.ordinary,carry _ b.pending,b.repair⟩

theorem Result.single (h : Result u (keys B i j,sel,ban) ((lookup B u i j).column sel)
    (oneHit L u i j sel p) w) : Short.Single L u p i j sel ban w.1 := by
  rcases h with ⟨rfl,z⟩|⟨a,eligible,r,c⟩
  · exact .inl (.inl ⟨rfl,fun a e => e.2.1 (z a ⟨e.1,e.2.2⟩)⟩)
  by_cases nz : (lookup B u i j).column sel a = 0
  · exact .inr ⟨a,r,nz,c nz⟩
  exact .inl (.inr ⟨a,⟨eligible.1,nz,eligible.2⟩,r⟩)

theorem Result.sum (h : Result u (keys B i j,2,free) (B.A i+B.A j)
    (sumHit L u i j p) w) : Short.SumTest L u p i j w := by
  rcases h with ⟨rfl,z⟩|⟨a,eligible,r,c⟩
  · exact .inl ⟨rfl,fun a ha => (show ∀ a b : Bit, a+b=0 → a=b by decide) _ _ (z a ⟨ha,by simp [Dispatch.free]⟩)⟩
  exact .inr ⟨a,r,eligible.1,c⟩

def OneSearch (x : Date π) (u : Front (Fin n)) (read : Decode R Y) (U : OpenAt R)
    (L : Short.Guide B) (i j : Fin n) (sel : ℕ) :=
  ∀ b : Ban, Check x u read U (keys B i j,sel,b)
    ((lookup B u i j).column sel) (oneHit L u i j sel)

theorem OneSearch.once (h : OneSearch x u D.read U L i j sel) :
    Short.Once (x.account D U u) L u i j π.price (π.tools D A) sel := by
  intro s ok ban
  obtain ⟨cost,hit⟩ := (h ban).run (D := D) one_mono ok A
  exact ⟨cost,hit.single⟩

structure TwoSearch (x : Date π) (u : Front (Fin n)) (read : Decode R Y) (U : OpenAt R)
    (L : Short.Guide B) (i j : Fin n) : Prop where
  origin : ∀ a, B.A i a ≠ 0 → L.ordinary a
  first : OneSearch x u read U L i j 0
  second : OneSearch x u read U L i j 1
  both : Check x u read U (keys B i j,2,free) (B.A i+B.A j) (sumHit L u i j)

theorem TwoSearch.use (h : TwoSearch x u D.read U L i j) :
    Short.Both (x.account D U u) L u i j π.price (π.tools D A) := by
  refine ⟨h.origin,h.first.once,h.second.once,?_⟩
  intro s ok
  obtain ⟨cost,hit⟩ := h.both.run (D := D) sum_mono ok A
  exact ⟨cost,hit.sum⟩

end GMP.Queries.Posts
