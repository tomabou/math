import FastLDMI.Egret.Support

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse


variable {C : Context U V K}

/-- All public evaluations of a local list use the same compact order. -/
def Observed (L : Ledger U V K) (x : U → K) (z : List K × (ℕ → K)) :=
  z.1 = (special L.entries).map (act x) ∧ ∀ r ∈ L.rods, z.2 r.key = L.cash x r.key

abbrev Send (U K : Type) := (U → K) → Pulse (List K × (ℕ → K))

def Fast (L : Ledger U V K) (send : Send U K) (n : ℕ) :=
  ∀ x, (send x).Ensures (Observed L x) n

def move (ι : U → V) (x : U → K) (i : U) := do
  let j ← Pulse.read ι i
  let y ← Pulse.read x i
  let b ← Pulse.join j y
  ref (some b)

def load (ι : U → V) (J : List U) (x : U → K) (z : V → K) :=
  Heron.Write.applyAll J z (move ι x)

def reset (ι : U → V) (J : List U) (z : V → K) :=
  Heron.Write.applyAll J z fun i => do
    let j ← Pulse.read ι i
    let b ← Pulse.join j (0:K)
    ref (some b)

/-- The full zero workspace is allocated once in preprocessing. Each call
writes the listed slots and clears those same slots before returning. -/
def dispatch (C : Context U V K) (T : Folio U V K) (J : List U) (z : V → K)
    (x : U → K) := do
  let y ← load C.embed J x z
  let b ← T.fast y
  let _ ← reset C.embed J y
  ref b

theorem load_time (ι : U → V) (J : List U) (x : U → K) (z : V → K) :
    (load ι J x z).time ≤ 3+J.length*33 :=
  Heron.Write.cost _ _ (n:=14) (fun _ => le_rfl)

theorem reset_time (ι : U → V) (J : List U) (z : V → K) :
    (reset ι J z).time ≤ 3+J.length*29 :=
  Heron.Write.cost _ _ (n:=10) (fun _ => le_rfl)

def restrictTo (J : List U) (x : U → K) (i : U) := if i ∈ J then x i else 0

theorem load_at (d : Fen.Frame C.dummy C.embed C.project) (i : U) :
    (load C.embed J x 0).val (C.embed i) = restrictTo J x i := by
  unfold load restrictTo
  split
  next m =>
    refine Heron.Write.set _ ⟨i,m,rfl⟩ ?_
    intro j _ v n
    simp only [move,bind_val,Pulse.read,Pulse.join,ref_val,Option.some.injEq,Prod.mk.injEq] at n
    rw [← n.2,d.inj n.1]
  next m =>
    refine Heron.Write.unchanged _ ?_
    intro j v a n
    simp only [move,bind_val,Pulse.read,Pulse.join,ref_val,Option.some.injEq,Prod.mk.injEq] at n
    exact m (d.inj n.1 ▸ v)

theorem load_other (d : Fen.Frame C.dummy C.embed C.project) {i : V}
    (m : ∀ j ∈ J, C.embed j ≠ i) : (load C.embed J x 0).val i = 0 := by
  refine Heron.Write.unchanged _ ?_
  intro j v a n
  simp only [move,bind_val,Pulse.read,Pulse.join,ref_val,Option.some.injEq,Prod.mk.injEq] at n
  exact m _ v n.1

theorem load_val (d : Fen.Frame C.dummy C.embed C.project) (J : List U) (x : U → K) :
    (load C.embed J x 0).val = C.lift (restrictTo J x) := by
  funext i
  by_cases m : i ∈ C.dummy
  · rw [load_other d (fun j _ g => d.native j (g.symm ▸ m))]
    exact (Fen.clean _ _ _ _ m).symm
  rw [← d.full _ m,load_at d]
  exact (Fen.Frame.val (d:=d) _).symm

theorem restored (d : Fen.Frame C.dummy C.embed C.project) (J : List U) (x : U → K) :
    (reset C.embed J (load C.embed J x 0).val).val = 0 := by
  funext i
  by_cases e : ∃ j ∈ J, C.embed j = i
  · obtain ⟨j,t,rfl⟩ := e
    refine Heron.Write.set _ ⟨j,t,rfl⟩ ?_
    intro a _ y u
    simp [Pulse.read,Pulse.join] at u
    exact u.2.symm
  push Not at e
  unfold reset
  rw [Heron.Write.unchanged]
  · exact load_other d e
  intro j v a n
  simp [Pulse.read,Pulse.join] at n
  exact e _ v n.1

end
end FastLDMI.Egret
