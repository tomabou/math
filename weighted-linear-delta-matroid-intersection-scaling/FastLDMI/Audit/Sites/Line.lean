import FastLDMI.Audit.Sites.Harvest
import FastLDMI.TS2.Flat.Survey

/-!
A flat line calls its fast-recovery constructor on the existing
descriptor. Every invocation below is backed by the premise of
`LineRows.cons`, and the value and time are taken together.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

theorem pulse_eq {A : Type} {p q : Pulse A} (a : p.val = q.val) (b : p.time = q.time) :
    p = q := by
  cases p; cases q
  dsimp only at a b
  subst_vars; rfl

theorem call_eq {A Z : Type} {p : Scaling.Task A Z} {x : A} {y : Z}
    (e : p.Deterministic) (fallback : Z) (z : p x y m) :
    Pulse.call p e x fallback = Pulse.invoke ⟨y,m⟩ := by
  obtain ⟨a,b⟩ := Pulse.call_run (p:=p) (x:=x) e fallback z
  exact pulse_eq a b

open TS2.Flat
noncomputable section
variable [Fintype V] [DecidableEq K] {A : Label V K} {P : List (Label V K)}
    {L : List (Line V K)} {J : Api V K}

def pushRow (B : Matrix V V K) (X : Label V K) (L : List (Line V K))
    (J : Api V K) (t : ℕ) := do
  let x ← Pulse.ref X.pivot
  let r ← Pulse.read (fun i => B i) x
  let T ← ask L r
  let y ← Pulse.invoke ⟨J,t⟩
  let v ← TS2.Flat.emit y T
  let e ← Pulse.join y.val v
  Pulse.cons e L

inductive LineRows (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List (Label V K) → List (Line V K) → ℕ → Prop
  | nil : LineRows h B k [] [] (steps [.read,.jump,.write])
  | cons {X P L t J i} : LineRows h B k P L t →
      HarvestRows TF.standardOrder h B k X J.val i →
      LineRows h B k (X::P) (pushRow B X L J i).val
        (steps [.read,.jump,.read,.read,.jump,.read]+t+1+(pushRow B X L J i).time)

theorem push_exact (e : Fintype.card V ≤ 2^k) (a : InFrame d h B A)
    (z : HarvestRows TF.standardOrder h B k A J.val m) (L : List (Line V K)) :
    push d h B k A.site L = pushRow B A L J m := by
  have f : init d h B k A.site = Pulse.invoke ⟨J,m⟩ :=
    call_eq (p:=TS2.Flat.prepare d h B k) (x:=A.site) (prepare_single d h B k) _ ((prepare_iff e a).mpr z)
  unfold push
  rw [f]
  rfl

theorem line_pad (e : Fintype.card V ≤ 2^k) (a : ∀ A ∈ P, InFrame d h B A) :
    LineRows h B k P (build d h B k (project P)).val (build d h B k (project P)).time := by
  induction P with
  | nil => exact .nil
  | cons A P ih =>
    have b := a A (.head _)
    obtain ⟨⟨E,m,q⟩,v⟩ := TS2.Fetch.builds d b.clean b.active e
    have r := (harvest_iff e b).mp q
    let J : Api V K := ⟨E,(v E m q).2.2.2⟩
    have f := push_exact (J:=J) e b r (build d h B k (project P)).val
    have c := build_cons d h B k A.site (project P)
    rw [show project (A::P) = A.site :: project P by rfl,c.1,c.2,f]
    exact .cons (J:=J) (ih fun _ y => a _ (.tail _ y)) r

theorem line_drop (e : Fintype.card V ≤ 2^k) (a : ∀ A ∈ P, InFrame d h B A)
    (z : LineRows h B k P L m) :
    (build d h B k (project P)).val = L ∧ (build d h B k (project P)).time = m := by
  induction z with
  | nil => exact ⟨rfl,rfl⟩
  | @cons X P L t J i _ y ih =>
    obtain ⟨v,w⟩ := ih (fun _ y => a _ (.tail _ y))
    have f := push_exact (J:=J) e (a _ (.head _)) y L
    have c := build_cons d h B k X.site (project P)
    rw [v,w,f] at c
    exact c

end

end FastLDMI.Audit.Sites
