import FastLDMI.ClosedActions.Two

/-! Consume data returned by the local procedure. The interpretation maps each stored route to its original action only in the proof. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def next {A B : Type} (p : MM.Result A) (k : A → MM.Result B) : MM.Result B :=
  let y := k p.value
  ⟨y.value,p.cost+1+y.cost⟩

theorem next_eq {A B C D : Type} (i : A → B) (j : C → D)
    (p : MM.Result A) (q : Pulse B) (k : A → MM.Result C) (f : B → Pulse D)
    (e : interpret i p = bill q) (u : ∀ a, interpret j (k a) = bill (f (i a))) :
    interpret j (next p k) = bill (q >>= f) := by
  have ev : i p.value = q.val := congrArg MM.Result.value e
  have ec : p.cost = q.time := congrArg MM.Result.cost e
  change _ = MM.Result.mk (f q.val).val (q.time+1+(f q.val).time)
  rw [← ev,← ec]
  exact congrArg (fun z : MM.Result D => MM.Result.mk z.value (p.cost+1+z.cost)) (u p.value)

def perform (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V)
    (p : V → ℤ) (F : Square V K) (b : ℕ) : MM.Result (PairResult V K) :=
  chain (Pulse.ref x.q) fun q =>
  chain (Tier.Weak.screen v mate false) fun t =>
  chain (Tier.Weak.load v t x p F b) fun y =>
  next (lower β v y mate owner g t b) fun o =>
  bill (exportResult v t q o)

theorem perform_eq (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V)
    (p : V → ℤ) (F : Square V K) (b : ℕ) :
    interpret (pairResult v β) (perform β v x mate owner g p F b) =
      bill (Tier.Weak.perform (Gliding.Weak.program β) v x mate owner g p F b) := by
  unfold perform Tier.Weak.perform
  apply chain_eq
  intro q
  apply chain_eq
  intro t
  apply chain_eq
  intro y
  apply next_eq (pairResult v β)
  · exact lower_eq ..
  intro o
  exact exportResult_eq ..

end
end FastLDMI.ClosedActions

/-! Execute the two routes once on an ordinary matrix or on each axis in turn. The call order uses the actual returned matrices. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}

def applyPair (v : Axis V) (β : MM.Bank) (p : Pair V K) (X : Square V K) :=
  next (execute v β X p.1) fun R =>
  execute v β R p.2

theorem applyPair_eq (v : Axis V) (β : MM.Bank) (p : Pair V K) (X : Square V K) :
    applyPair v β p X = paid (dual v β p X) := by
  simp only [applyPair,execute_eq]
  rfl

theorem applyPair_cost (v : Axis V) (β : MM.Bank) (p : Pair V K) (X : Square V K) :
    let Y := (execute v β X p.1).value
    (applyPair v β p X).cost =
      charges v β (visited v β X p.1) + 5*p.1.joins + 1 +
        (charges v β (visited v β Y p.2) + 5*p.2.joins) := by
  simp only [applyPair,next,execute_cost]

def rotate (v : Axis V) (β : MM.Bank) (p : Pair V K) (X : Square V K) :=
  next (applyPair v β p X) fun R =>
  chain (Pulse.flip v v R) fun T =>
  next (applyPair v β p T) fun Y =>
  bill (Pulse.flip v v Y)

theorem rotate_eq (v : Axis V) (β : MM.Bank) (p : Pair V K) (X : Square V K) :
    rotate v β p X = paid (Tier.WeakPrice.rotate v (dual v β p) X) := by
  simp only [rotate,applyPair_eq]
  rfl

end
end FastLDMI.ClosedActions
