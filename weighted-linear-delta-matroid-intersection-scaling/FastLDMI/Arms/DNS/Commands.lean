import FastLDMI.Arms.DNS.Walk
import FastLDMI.Arms.DNS.Meld
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # One deterministic step

The fixed slot budget `tick` covers the path and rest-list destructors,
component-name lookups, slot probes and scalar branch tests, choosing the
smaller side by cached lengths, and a constant number of slot and pointer
writes. Updating a segment, relabeling, and copying lists are additional
traversals charged by `contract`. Every halted branch returns the current
segment index by reference.
-/

def Outcome (h : V → V) (B : Matrix V V K) (G : Gauge V) : Option (List V) → Prop
  | none => ∀ u, G.accept u → ¬ u.Nonempty
  | some r => r.Nodup ∧ Side h B G.space r.toFinset

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


inductive Command (V : Type)
  | stop (out : Option (List V))
  | step (S : Search V) (fee : ℕ)

def Follows (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V)
    (k : ℕ) (A : Search V) : Command V → Prop
  | .stop u => Outcome h B G u
  | .step S t => Next h B G xs k A S t

def resumeSearch (A : Search V) : Command V :=
  match A.rest with
  | [] => .stop none
  | x :: r =>
    match A.slots (A.cells.name x) with
    | none => .step (A.edit (A.cells.name x) none r []) tick
    | some v => .step (A.edit (A.cells.name x) (some ⟨v.pin,true⟩) r [x]) tick

def resolve (A : Search V) (m : ℕ) (x : V) (l : List V) : Command V :=
  let u := A.cells.cell (A.cells.name x)
  if u.length < m then .stop (some u)
  else .step (A.edit (A.cells.name x) none A.rest l) tick

def loopBack (D : Operations V) (A : Search V) (x : V) (P : Pin V) : List V → Command V
  | [] => .stop none
  | y :: l =>
    match A.slots (A.cells.name y) with
    | none => .stop none
    | some v =>
      let c := contract D A x y l P v.pin
      .step c.result c.time

def target (D : Operations V) (A : Search V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) : Command V :=
  if A.cells.name i = A.cells.name x then
    .step (A.edit (A.cells.name x) (some ⟨⟨p,r⟩,true⟩) A.rest A.path) tick
  else
    match A.slots (A.cells.name i) with
    | none => .step (A.edit (A.cells.name x) none A.rest l) tick
    | some v =>
      if v.onPath then loopBack D A x ⟨p,i :: r⟩ l
      else .step (A.edit (A.cells.name i) (some ⟨v.pin,true⟩) A.rest (i :: x :: l)) tick

def command (D : Operations V) (m : ℕ) (A : Search V) : Command V :=
  match A.path with
  | [] => resumeSearch A
  | x :: l =>
    match A.slots (A.cells.name x) with
    | none => .stop none
    | some v =>
      match v.pin.need with
      | [] => resolve A m x l
      | i :: r => target D A x l v.pin.role i r

theorem Ok.resumeSearch (g : Ok h B G xs k A) (d : Supplies h B G xs k D) (e : A.path = []) :
    Follows h B G xs k A (Search.resumeSearch A) := by
  unfold Search.resumeSearch
  cases a : A.rest with
  | nil => exact g.exhausted d a e
  | cons x r =>
    dsimp only
    cases q : A.slots (A.cells.name x) with
    | none => exact g.skip e a q
    | some v =>
      rcases v with ⟨P,_|_⟩
      · exact g.start e a q
      have j := g.localize (i := x) (g.members x (by rw [a];simp))
      have t := j.active.mp (by rw [q];rfl)
      simp [e,touches] at t

theorem Ok.resolve (g : Ok h B G xs k A) (d : Supplies h B G xs k D)
    (e : A.path = x :: l)
    (a : A.slots (A.cells.name x) = some ⟨⟨p,[]⟩,true⟩) :
    Follows h B G xs k A (Search.resolve A G.space.card x l) := by
  have t := g.trail
  rw [e] at t
  simp only [Search.resolve]
  split
  next h =>
    have y := g.ground.nodup (A.cells.name x)
    refine ⟨y,(g.pin t.head a).success (List.length_pos_of_mem (g.own t.head)) ?_⟩
    refine ⟨fun _ z => (g.ground.mem.mp (List.mem_toFinset.mp z)).1,?_⟩
    intro w
    have j := card_le_card w
    rw [List.toFinset_card_of_nodup y] at j
    omega
  next h => exact g.kill e (g.total d t.head (le_of_not_gt h))

theorem Ok.loopBack (g : Ok h B G xs k A) (d : Supplies h B G xs k D)
    (e : A.path = x :: l)
    (a : A.slots (A.cells.name x) = some ⟨P,true⟩)
    (p : i ∈ G.space) (f : G.forces x i)
    (q : A.cells.name i ≠ A.cells.name x)
    (r : touches A.cells A.path (A.cells.name i)) :
    Follows h B G xs k A (Search.loopBack D A x P l) := by
  cases l with
  | nil =>
    rw [e,touches_cons] at r
    have z := r.resolve_left (Ne.symm q)
    simp [touches] at z
  | cons y t =>
    obtain ⟨Q,b⟩ := g.entered (show y ∈ A.path by simp [e])
    rw [Search.loopBack,b]
    exact g.contract d e a b (g.cycle e p f q r)

theorem Ok.target (g : Ok h B G xs k A) (d : Supplies h B G xs k D)
    (e : A.path = x :: l)
    (a : A.slots (A.cells.name x) = some ⟨⟨p,i :: r⟩,true⟩) :
    Follows h B G xs k A (Search.target D A x l p i r) := by
  have t := g.trail
  rw [e] at t
  obtain ⟨u,f⟩ := (g.pin t.head a).forced (g.own t.head)
  unfold Search.target
  split
  · exact g.drop e a (by assumption)
  next q =>
    cases z : A.slots (A.cells.name i) with
    | none => exact g.kill e (g.follow u z f)
    | some v =>
      rcases v with ⟨P,_|_⟩
      · exact g.push e u f z
      exact g.loopBack d e a u f q ((g.localize u).active.mp (by rw [z];rfl))

theorem Ok.command (g : Ok h B G xs k A) (d : Supplies h B G xs k D) :
    Follows h B G xs k A (Search.command D G.space.card A) := by
  unfold Search.command
  cases e : A.path with
  | nil => exact g.resumeSearch d e
  | cons x l =>
    obtain ⟨⟨p,q⟩,a⟩ := g.entered (show x ∈ A.path by simp [e])
    dsimp only
    rw [a]
    cases q with
    | nil => exact g.resolve d e a
    | cons i r => exact g.target d e a

end Search

end FastLDMI.Arms.DNS
