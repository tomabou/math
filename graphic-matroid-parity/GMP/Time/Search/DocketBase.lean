import GMP.Time.Search.CertFresh

/-!
# One physical orientation and its inactive target slots
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

structure Card where
  b : System
  name : Names
  stage : Phase
  scan : Mini.Rel
  free : Pred

def Card.replace (q : Card) (t : Phase) (C : Mini.Rel) : Card := {q with stage := t, scan := C}
def Card.atGraph (q : Card) (b : System) : Card := {q with b := b}
def Card.atTime (q : Card) (d : ℕ) : Card := q.atGraph (Cert.Clock q.b d)
def Card.note (q : Card) (i j : ℕ) := q.replace (noted q.stage i j) q.scan
def Card.openAt (q : Card) (u : Bool) (i : ℕ) := q.atGraph (alter q.b u i)
def Card.track (q : Card) (P : Pred) : Card := {q with free := P}

def front (q : Card) (d x : ℕ) (J : Mini.Rel) := Cert.Front q.b d x q.stage.equiv q.scan J
def closed (q : Card) := Cert.Firm q.b q.stage
def Stable (q : Card) (d x : ℕ) (J : Mini.Rel) := front q d x J ∧ closed q

def cache (s : Shelf X) (u : Bool) := face s.2.2.2 u

structure Held {X : Type} (p : Library X) (q : Card) (s : Shelf X) : Prop where
  valid : p.Valid q.b.k q.b.n q.b.z q.name s
  stored : Stored q.b q.stage q.scan (cache s q.b.up)
  shown : Touch.Shows q.b.k s.2.2.2.2 q.free
  live : ∀ i, liveSlot q.b i → i < q.b.n
  targets : ∀ i, q.free i → i < q.b.n

open Finset
open Classical in
noncomputable def visible (k : ℕ) (P : Pred) := (range k).filter P

noncomputable def tokens (k : ℕ) (P : Pred) := (visible k P).card

noncomputable def amount (q : Card) (r : ℕ) :=
  Cert.balance q.b.k q.b.n q.stage q.scan r + (62+r)*tokens q.b.k q.free

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}


theorem Held.good (u : Held p q s) : Good q.b := Cert.good u.stored
theorem Held.ready (u : Held p q s) : Ready q.b (p.panel s) := u.valid.ready
theorem Held.atTime (u : Held p q s) (d : ℕ) : Held p (q.atTime d) s :=
  ⟨u.valid,Cert.Clock.stored u.stored d,u.shown,u.live,u.targets⟩

theorem Stable.atTime (u : Stable q d x J) (f : ℕ) : Stable (q.atTime f) d x J :=
  ⟨Cert.Clock.front u.1 f,u.2⟩

theorem Stable.mono (u : Stable q d x J) (e : Included J J') (w : x ≤ y) : Stable q d y J' :=
  ⟨Cert.Front.mono u.1 e w,u.2⟩

def setFace (s : Shelf X) (u : Bool) (f : Face) :=
  Library.reset s (save s.2.2.2 u f)

theorem cache_set (s : Shelf X) (u : Bool) (g : Face) : cache (setFace s u g) u = g :=
  face_save _ _ _

theorem Held.set (u : Held p q s) (v : Stored q.b t C g) :
    Held p (q.replace t C) (setFace s q.b.up g) :=
  ⟨u.valid.reset _,by change Stored q.b t C (cache _ q.b.up); rwa [cache_set],u.shown,u.live,
    u.targets⟩

end GMP.Search.Docket

