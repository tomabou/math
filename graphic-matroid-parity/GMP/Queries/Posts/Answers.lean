import GMP.Queries.Posts.Directory

/-!
# Exact and restricted searches

In a restricted call only the position and the color carry
semantic information. In a full search both field entries are
needed to decide the minor.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {D : Control f} {B : Board (Fin n)} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing}

def CorrectAt (B : Board (Fin n)) (u : Front (Fin n)) (i j : Fin n) (sel : ℕ) : Claim n :=
  fun l w => (lookup B u i j).column sel l ≠ 0 ∧ w.1 = (lookup B u i j).report l

def WitnessAt (u : Front (Fin n)) (v : Fin n → Bit) : Claim n :=
  fun l w => v l ≠ 0 ∧ w.1.1 = true ∧ w.1.2.1 = l.val ∧
    w.1.2.2.1 = (u.tint l).val

def FullAccess (x : Date π) (u : Front (Fin n)) (p : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) (sel : ℕ) (ban : Ban) :=
  ∃ target, (sel = target ∨ (sel = 2 ∧ (lookup B u i j).Confined ∧ target = 1)) ∧
    Ready x u p (keys B i j,sel,ban) ((lookup B u i j).column target) (CorrectAt B u i j target)

def BasicAccess (x : Date π) (u : Front (Fin n)) (p : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) (code : ℕ) (ban : Ban) (v : Fin n → Bit) :=
  Ready x u p (keys B i j,code,ban) v (WitnessAt u v)

theorem Result.exact {code : ℕ} (h : Result u (keys B i j,code,ban) ((lookup B u i j).column sel)
    (CorrectAt B u i j sel) w) : (lookup B u i j).Answers sel ban w.1 := by
  rcases h with ⟨rfl,z⟩|⟨l,⟨k,b⟩,nz,eq⟩
  · exact .inl ⟨rfl,fun a h => h.2.1 (z a ⟨h.1,h.2.2⟩)⟩
  · exact .inr ⟨l,⟨k,nz,b⟩,eq⟩

theorem Result.partial {code : ℕ} {v : Fin n → Bit}
    (h : Result u (keys B i j,code,ban) v (WitnessAt u v) w)
    (e : (lookup B u i j).column sel = v) :
    (lookup B u i j).Partial sel ban w.1 := by
  subst v
  rcases h with ⟨rfl,z⟩|⟨l,⟨k,b⟩,nz,g,row,color⟩
  · exact ⟨absent.1,.inl ⟨rfl,fun a h => h.2.1 (z a ⟨h.1,h.2.2⟩)⟩,rfl,rfl,rfl⟩
  · exact ⟨_,.inr ⟨l,⟨k,nz,b⟩,rfl⟩,g,row,color⟩

theorem FullAccess.run (e : FullAccess x u D.read B i j sel ban) (h : Good x u s) :
    let z := (π.service D).directory.seek.run (s,keys B i j,sel,ban)
    z.1.1 = s ∧ z.2 ≤ π.price ∧ (lookup B u i j).Verified sel ban z.1.2 := by
  obtain ⟨t,choice,e⟩ := e
  obtain ⟨v,c,w,r,a⟩ := Ready.seek (D := D) e h
  refine ⟨v,c,?_⟩
  rw [r]
  rcases choice with rfl|⟨two,one,rfl⟩
  · exact .inl a.exact
  exact .inr ⟨two,one,a.exact⟩

theorem BasicAccess.run {code : ℕ} {v : Fin n → Bit}
    (e : BasicAccess x u D.read B i j code ban v) (h : Good x u s)
    (eq : (lookup B u i j).column sel = v) :
    let z := (π.service D).directory.seek.run (s,keys B i j,code,ban)
    z.1.1 = s ∧ z.2 ≤ π.price ∧ (lookup B u i j).Partial sel ban z.1.2 := by
  obtain ⟨v,c,w,r,a⟩ := Ready.seek (D := D) e h
  exact ⟨v,c,by rw [r]; exact a.partial eq⟩

def FullSearch (x : Date π) (u : Front (Fin n)) (p : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) :=
  ∀ sel ≤ 2, ∀ ban : Ban, FullAccess x u p B i j sel ban

structure BasicSearch (x : Date π) (u : Front (Fin n)) (p : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) : Prop where
  forced : B.forced i j
  confined : ∃ t, u.On (B.A j) t
  inside : BasicAccess x u p B i j 3 free (B.A j)
  outside : ∀ l, u.keep l = true → B.A j l ≠ 0 →
    BasicAccess x u p B i j 4 (exclude ((lookup B u i j).report l)) (B.A i)

end GMP.Queries.Posts
