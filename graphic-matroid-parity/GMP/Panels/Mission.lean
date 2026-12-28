import GMP.Panels.Flight

/-!
# Invariant for interrupted descents

A pending auxiliary descent carries an implication from the witness it
seeks to the justification of its repair. Starting a different auxiliary
descent replaces both the request and the implication.
-/

namespace GMP.Panels.Short

open Stack Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)} (L : Guide B)
  {x y i j a b : Fin n} {u : Front (Fin n)} {s : Buffer}
  {m : Bool × Issue} {z : Alert}

inductive Mission (u : Front (Fin n)) (s : Buffer) (x y : Fin n) :
    Fin n → Fin n → Bool × Issue → Prop where
  | main {i j : Fin n} {t : Issue} (prior : Ladder B u s x y i j) :
      Mission u s x y i j (true,t)
  | live {i : Fin n} {t : Issue} (ord : L.ordinary i) (keep : u.keep i = true)
      (use : Vital B i → L.justified t) : Mission u s x y i i (false,t)
  | pair {i j : Fin n} {t : Issue} (oi : L.ordinary i) (oj : L.ordinary j)
      (eq : B.level i = B.level j) (req : u.Request i j)
      (use : B.Possible i j → L.justified t) : Mission u s x y i j (false,t)

def taskAfter (m : Bool × Issue) (z : Alert) : Bool × Issue :=
  if z.1.1 = 4 then m else (false,z.2)

variable {L}

namespace Mission

theorem ready (h : Mission L u s x y i j m) : Ready L u i j := by
  cases h with
  | main old => exact .pair old.reach old.request
  | live ord keep => exact .one rfl ord keep
  | pair oi oj eq req => exact .pair (.root (L.paired i j oi oj eq)) req

theorem finish (h : Mission L u s x y i j m) (acc : B.Accurate u)
    (zero : B.level i = 0) :
    if m.1 then Reports B x y s true else L.justified m.2 := by
  cases h with
  | main old =>
    have leaf := acc.origins zero (old.reach.level.symm.trans zero) old.request
    exact old.stored leaf trivial
  | live _ keep use => exact use (.leaf zero ((acc.source _ zero).1.symm.trans keep))
  | pair _ _ eq req use => exact use ⟨[],acc.origins zero (eq.symm.trans zero) req⟩

theorem descend (h : Mission L u s x y i j m) (cross : Cross (B.A i) (B.A j) a b)
    (req : u.Request a b) :
    Mission L u (s.setIfInBounds (B.level i - 1) (a.val,b.val)) x y a b m := by
  cases h with
  | main old => exact .main (old.push cross req)
  | live => exact False.elim (cross (mul_comm _ _))
  | pair oi oj eq _ use =>
    have l := Board.row_level eq cross.left
    have r := Board.row_level eq cross.flip.left
    exact .pair (cross.left.elim (L.follows _ oi _) (L.follows _ oj _))
      (cross.flip.left.elim (L.follows _ oi _) (L.follows _ oj _))
      (Nat.succ.inj (l.symm.trans r)) req (fun ⟨_,tail⟩ => use ⟨_,.up cross tail⟩)

theorem single (h : Mission L u s x y i i m) (keep : u.keep a = true)
    (g : B.A i a ≠ 0) :
    Mission L u (s.setIfInBounds (B.level i - 1) (a.val,a.val)) x y a a m := by
  cases h with
  | main old => exact False.elim (old.request.2.2 rfl)
  | live ord _ use => exact .live (L.follows i ord a g) keep (fun tail => use (.up g tail))
  | pair _ _ _ req => exact False.elim (req.2.2 rfl)

theorem follow (h : Mission L u s x y i j m) (law : Plan L u i j z)
    (go : 4 ≤ z.1.1) :
    ∃ a b : Fin n, z.1.2 = (a.val,b.val) ∧ B.level i = B.level a + 1 ∧
    Mission L u (s.setIfInBounds (B.level i - 1) z.1.2) x y a b (taskAfter m z) := by
  cases law with
  | left tag | right tag | join tag => omega
  | descend code req minor =>
    simp only [taskAfter,code,ite_true]
    exact ⟨_,_,rfl,Board.row_level h.ready.level minor.left,h.descend minor req⟩
  | single code same keep g =>
    subst j
    simp only [taskAfter,code,ite_true]
    exact ⟨_,_,rfl,B.adjacent _ _ g,h.single keep g⟩
  | live code lower ord keep use =>
    simp [taskAfter,code]
    exact ⟨_,_,⟨rfl,rfl⟩,lower,.live ord keep use⟩
  | independent code lower eq oa ob req use =>
    simp [taskAfter,code]
    exact ⟨_,_,⟨rfl,rfl⟩,lower,.pair oa ob eq req use⟩

end Mission
end GMP.Panels.Short
