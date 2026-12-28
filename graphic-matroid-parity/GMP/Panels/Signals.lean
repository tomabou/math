import GMP.Panels.ShortPlan

/-!
# Primitive decisions for odd short-regime rectangles

The two extra bits of a crossing response describe a selected auxiliary
edge. The field entries in the reply describe the actual row. A false
hit is recorded as a request for a one-row or two-row check.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Stack UMP.Root

def faultL (r : Reply) : Run Bool :=
  branch (ret r.1) (fun _ => isZero r.2.2.2.1) (fun _ => ret false)

def faultR (r : Reply) : Run Bool :=
  branch (ret r.1) (fun _ => isZero r.2.2.2.2) (fun _ => ret false)

def issue (k : Keys) (row sel : ℕ) : Issue := (k.1,row,k.2.1,k.2.2,sel)

def live (k : Keys) (sel : ℕ) (a : Reply) : Alert :=
  ((5,a.2.1,a.2.1),issue k a.2.1 sel)

def apart (k : Keys) (sel : ℕ) (a b : Reply) : Alert :=
  ((6,a.2.1,b.2.1),issue k a.2.1 sel)

def lower (a b : Reply) : Alert := ((4,a.2.1,b.2.1),none)
def eraseL : Alert := ((0,0,0),none)
def eraseR : Alert := ((1,0,0),none)
def agree : Alert := ((2,0,0),none)
def support : Alert := ((3,0,0),none)

/-- The repair premise for a false single crossing. -/
structure Obstacle {n : ℕ} {B : Board (Fin n)} (L : Guide B) (u : Front (Fin n))
    (p : Issue → Prop) (i j a : Fin n) (sel : ℕ) : Prop where
  keep : u.keep a = true
  ordinary : L.ordinary a
  lower : B.level i = B.level a + 1
  pending : p (issue (keys B i j) a.val sel)
  repair : Vital B a → L.justified (issue (keys B i j) a.val sel)

/-- A physical single crossing either answers its scalar query or
touches both auxiliary paths. For the latter case one liveness
descent supplies the only missing premise. -/
def Single {n : ℕ} {B : Board (Fin n)} (L : Guide B) (u : Front (Fin n))
    (p : Issue → Prop) (i j : Fin n) (sel : ℕ) (ban : Bool × ℕ) (r : Reply) : Prop :=
  let l := lookup B u i j
  l.Answers sel ban r ∨ ∃ a, r = l.report a ∧ l.column sel a = 0 ∧
    Obstacle L u p i j a sel

def Safe {n : ℕ} {B : Board (Fin n)} (L : Guide B) (u : Front (Fin n))
    (p : Issue → Prop) (i j : Fin n) (z : Alert) : Prop :=
  Plan L u i j z ∧ (4 < z.1.1 → p z.2)

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j a b : Fin n} {p p' : Issue → Prop} {sel : ℕ} {ban : Bool × ℕ}
  {r : Reply} {z : Alert}

theorem Safe.normal (law : Plan L u i j z) (bound : z.1.1 ≤ 4) :
    Safe L u p i j z := ⟨law,fun h => False.elim (Nat.not_lt_of_le bound h)⟩

theorem Safe.left (h : u.Empty (B.A i)) : Safe L u p i j eraseL :=
  .normal (.left rfl h) (by decide)

theorem Safe.right (h : u.Empty (B.A j)) : Safe L u p i j eraseR :=
  .normal (.right rfl h) (by decide)

theorem Safe.descend (req : u.Request a b) (cross : Cross (B.A i) (B.A j) a b) :
    Safe L u p i j (lower ((lookup B u i j).report a) ((lookup B u i j).report b)) :=
  .normal (.descend rfl req cross) (by change 4 ≤ 4; exact le_rfl)

theorem Safe.merge (req : u.Request i j) (cert : Certified B.A u (u.join i j)) :
    Safe L u p i j support :=
  .normal (.join (.inr rfl) (fun e => req.2.2 (congrArg u.tint e)) cert) (by decide)

theorem Obstacle.mono (h : Obstacle L u p i j a sel) (g : ∀ t, p t → p' t) :
    Obstacle L u p' i j a sel :=
  ⟨h.keep,h.ordinary,h.lower,g _ h.pending,h.repair⟩

theorem Obstacle.live (h : Obstacle L u p i j a sel) :
    Safe L u p i j (Short.live (keys B i j) sel ((lookup B u i j).report a)) :=
  ⟨.live rfl h.lower h.ordinary h.keep h.repair,fun _ => h.pending⟩

theorem Single.mono (h : Single L u p i j sel ban r) (g : ∀ t, p t → p' t) :
    Single L u p' i j sel ban r := by
  rcases h with good|⟨a,e,f,o⟩
  · exact .inl good
  · exact .inr ⟨a,e,f,o.mono g⟩

end GMP.Panels.Short
