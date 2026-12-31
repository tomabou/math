import Rank2.UniformForest.Support
import Rank2.UniformForest.Exterior

/-! A two-site test read from a materialized strip. Only the two
local ordinals and the physical row list are used by the executor. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}
variable {A : Wire} {c : ℕ} {r : Road m} {u : Tags m p}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N : ℕ}

abbrev Choice (p : ℕ) := Fin p × Fin p
abbrev Work (A : Wire) (m n p : ℕ) := Both A (Strips m n (Channel p))

noncomputable def localJob (A : Wire) (v : StripTest m p)
    (t : Fin n → Fin m) (j : Fin 2 → Fin n) :
    Select (Work A m n p) (Choice p) :=
  v.code.select (StripTest.access (Code.get (.seq .snd .snd)) t j)

@[macro_inline] def ready (A : Wire) (p : ℕ) (t : Fin n → Fin m)
    (j : Fin 2 → Fin n) :
    Reader (A:=Work A m n p)
      (StripTest.access (Code.get (.seq .snd .snd)) t j) 256 8 where
  room := by decide
  slot k := by
    rcases k with ⟨_,_⟩|⟨_,_⟩|_
    all_goals unfold StripTest.access;emit_ec

theorem trivialView (p : ℕ) : (Option.map (id : Choice p → Choice p)) = id := by
  funext o
  cases o <;> rfl

@[noinline,nospecialize] def safeProbe
    (g : Guard (Circuit.Reader A (Key 2 (Channel p) Unit))) (v : StripTest m p)
    (x : Reader g.spec 256 8) (j k : Channel p) :
    EC (v.code.test g.spec j k) 256 8 :=
  x.trial v.code j k

@[noinline,nospecialize] def bitRun (g : Guard (Fin p → Code A Flag))
    (z : ∀ i, EC (g.spec i) 256 8) (h : K → ℕ) (x : Storage A K) :=
  (Search.orderedChoose z (by decide)).run h x

@[noinline,nospecialize] def firstBit (g : Guard (Fin p → Code A Flag))
    (z : ∀ i, EC (g.spec i) 256 8) :
    FF (Flow.choose g.spec (Online.ordered Finset.univ)) 256 2 where
  run h x := bitRun g z h x
  ok := (Search.orderedChoose z (by decide)).ok
  same := (Search.orderedChoose z (by decide)).same

@[noinline,nospecialize] def column
    (g : Guard (Circuit.Reader A (Key 2 (Channel p) Unit))) (v : StripTest m p)
    (x : Reader g.spec 256 8) (f : Fin p → Channel p × Channel p) :
    FF (Flow.choose (fun i => v.code.test g.spec (f i).1 (f i).2)
      (Online.ordered Finset.univ)) 256 2 :=
  Guard.call (P:=fun r : Fin p → Code A Flag =>
      (∀ i, EC (r i) 256 8) →
      FF (Flow.choose r (Online.ordered Finset.univ)) 256 2)
    firstBit (fun i => v.code.test g.spec (f i).1 (f i).2)
    (fun i => safeProbe g v x (f i).1 (f i).2)

/-- Keep the source expression abstract while compiling the ordered
search. Specializing the closure for the two strip coordinates can
otherwise eagerly enumerate an entire wire's index type. -/
@[noinline,nospecialize] def onStrip
    (g : Guard (Circuit.Reader A (Key 2 (Channel p) Unit))) (v : StripTest m p)
    (x : Reader g.spec 256 8) :
    Marks (v.code.select g.spec).attempt id 256 9 := by
  rw [← trivialView p]
  refine attempted ?_
  unfold StripTest.select
  refine (column g v x (fun i => (.inl i,v.code.d))).bind (b':=5) ?_
  intro i
  refine (column g v x (fun j => (.inl i,.inl j))).bind (b':=2) ?_
  intro j
  exact FF'.label (view:=id) (i,j)

@[macro_inline] def step (A : Wire) (v : StripTest m p)
    (t : Fin n → Fin m) (j : Fin 2 → Fin n) :
    Marks (localJob A v t j).attempt id 256 9 := by
  let q : Circuit.Reader (Work A m n p) (Key 2 (Channel p) Unit) :=
    StripTest.access (Code.get (.seq .snd .snd)) t j
  exact Guard.call (P:=fun q : Circuit.Reader (Work A m n p) (Key 2 (Channel p) Unit) =>
      Reader q 256 8 → Marks (v.code.select q).attempt id 256 9)
    (fun g => onStrip g v) q (ready A p t j)

@[noinline,nospecialize] def action (A : Wire) (v : StripTest m p)
    (t : Fin n → Fin m) (j : Fin 2 → Fin n)
    (h : K → ℕ) (x : Storage (Work A m n p) K) :=
  (step A v t j).run h x

def task (A : Wire) (v : StripTest m p)
    (t : Fin n → Fin m) (j : Fin 2 → Fin n) :
    Marks (localJob A v t j).attempt id 256 9 where
  run := action A v t j
  ok := (step A v t j).ok
  same := (step A v t j).same

end Exterior
end Rank2.UniformForest
