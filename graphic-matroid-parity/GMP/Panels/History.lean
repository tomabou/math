import GMP.Panels.ScanStep

/-!
# Replaying the output of a capped sweep

The list of choices in this file is a logical trace. No such list
is stored. At each successful call the mask is updated immediately,
and the internal numerical state records the current terminal choices.
-/

namespace GMP.Panels.Stack.Arena

open GMP.Cost

variable {S X : Type} {n : ℕ} {D : Backend S} (G : Arena D X n)

inductive History : X → List (Traces n) → X → Prop where
  | nil (x : X) : History x [] x
  | cons {x y z : X} {p : Traces n} {ps : List (Traces n)}
      (step : G.change x p y) (rest : History y ps z) : History x (p::ps) z

/-- The direct labels already applied to a mask. Shell slots can all
carry the sentinel. Only final terminal choices are decoded later. -/
def applied (m : Mask) (ps : List (Traces n)) : Mask := ps.foldl (applyPath G.labels) m

inductive Scheduled (q : Buffer) : ℕ → Traces n → Prop where
  | nil (idx : ℕ) : Scheduled q idx []
  | cons {idx : ℕ} {i j : Fin n} {xs : Traces n}
      (root : G.central i j) (entry : q[idx]? = some (i.val,j.val))
      (rest : Scheduled q (idx+1) xs) : Scheduled q idx ((i,j)::xs)

def Exhausts (x : X) (xs : Traces n) : Prop :=
  ∀ i j, (i,j) ∈ xs → ¬ (G.board x).Possible i j

/-- Alternative checked comparison mechanisms can share the entire
sweep, including the cap, mask updates and the stopping proof. -/
structure Runs (program : Trial S) : Prop where
  persists : ∀ x p y, G.change x p y → ∀ i j, (G.board y).Possible i j →
    (G.board x).Possible i j
  test : ∀ x u w, G.Present x u w → 0 < G.fuel x → ∀ m i j, G.central i j →
    G.Tested x u w m i j (program.run ((w,G.labels,m),G.height,i.val,j.val))

def Finished (x : X) (u : Front (Fin n)) (w : Work S) (m : Mask) (cap count : ℕ)
    (xs : Traces n) (z : Run (Station S)) : Prop :=
  ∃ y v ps, G.Present y v z.1.2.1 ∧ G.History x ps y ∧
    z.1.2.2 = (G.labels,G.applied m ps) ∧
    z.1.1.1.2.2.1 = count + ps.length ∧ count + ps.length ≤ cap ∧
    (count + ps.length < cap → G.Exhausts y xs) ∧
    z.2 + G.account y v z.1.2.1 ≤ G.account x u w + 1 +
      (G.tariff+35)*xs.length + G.success*ps.length

variable {G} {program : Trial S} {x y : X} {i j : Fin n}
  {xs : Traces n} {ps : List (Traces n)} {u : Front (Fin n)} {w : Work S}

theorem Law.runs (law : G.Law) : G.Runs (standard D) :=
  ⟨law.persists,fun _ _ _ g free m _ _ root => law.test g free m root⟩

theorem Runs.back (p : G.Runs program) (h : G.History x ps y)
    (now : (G.board y).Possible i j) : (G.board x).Possible i j := by
  induction h with
  | nil => exact now
  | cons step _ ih => exact p.persists _ _ _ step i j (ih now)

theorem Runs.prepend (p : G.Runs program) (h : G.History x ps y)
    (miss : ¬ (G.board x).Possible i j) (later : G.Exhausts y xs) :
    G.Exhausts y ((i,j)::xs) := by
  intro a b g
  rcases List.mem_cons.mp g with eq|l
  · cases eq
    exact fun now => miss (p.back h now)
  · exact later _ _ l

theorem empty (ready : G.Present x u w) {cap count : ℕ} (under : count ≤ cap)
    (m : Mask) (q : Buffer) :
    G.Finished x u w m cap count [] (state G.height cap count q (w,G.labels,m),1) := by
  refine ⟨x,u,[],ready,.nil _,rfl,rfl,under,?_,?_⟩
  · simp [Exhausts]
  · simp [state,add_comm]

end GMP.Panels.Stack.Arena
