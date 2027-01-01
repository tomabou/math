import FastLDMI.Window.Cache.Finish

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

/-- Information needed from the scan at the next price. Records of full
groups play no role in a later transfer. -/
structure Pinned (D : Data V K) (s : State V K) (g : V → ℕ) (w : V → Record V) : Prop where
  valid : ∀ h, D.hub h = h → s.mode h = .pin → Interval D s g h (w h)

structure Sheet (V K : Type) where
  desk : Desk V K
  entries : V → Record V

structure Checkpoint (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ : ℕ) (s t : State V K) (y : Notebook V K)
    (w : V → Record V) (g : V → ℕ) (keep : V → Bool) (X : Sheet V K) : Prop where
  prior : ∃ n P R, Warm C z E M q c p κ n P R s y (fun i => (w i).cut)
  init : Evolve D (Scan.initial D) s
  final : Evolve D s t
  context : Context M q c p t
  closed : t.Closed M
  plays : X.desk.Plays D t univ p
  pinned : Pinned D t g X.entries
  dormant : ∀ h, D.hub h = h → s.mode h = .off → (X.entries h).cut = s.last
  advance : ∀ h, D.hub h = h → t.mode h = .pin →
    keepCut C y keep w h ≤ (X.entries h).cut

namespace Warm
variable (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
include u₀

theorem advanced (h : V) (a : D.hub h = h) (m : s.mode h ≠ .full) :
    keepCut C y keep w h ≤ (y.summary C p w g keep h).value.cut := by
  have k : keepCut C y keep w h ≤ s.last := by
    rw [keepCut,u₀.book.past.hub]
    split
    · exact (u₀.point _).1
    exact Nat.zero_le _
  simp only [Notebook.summary,u₀.book.now.hub,u₀.operating.program.mode,
    if_pos (show D.hub h = h ∧ s.mode h ≠ .full from ⟨a,m⟩),u₀.operating.program.last]
  split
  · exact k
  exact (fetch_cut (g := g) (p := p) h).ge

theorem eval_cut (h : V) :
    (y.evaluate C p w g keep).value h = (y.summary C p w g keep h).value := by
  let v := y.agenda.index
  let x := y.summary C p w g keep
  obtain ⟨e,_⟩ := fill_variable (f := x) (c := fun i => (x i).cost) v (reset V) (fun _ => le_rfl)
  exact congrFun e h

theorem at_finish {w₁ : V → Record V} (k : Evolve D s t) (a : Registry D s g w₁) : Pinned D t g w₁ :=
  ⟨fun h e x => (a.interval _ e (fun b => by
    have z := k.full u₀.clean.valid b; rw [z] at x;contradiction)).extend u₀.clean.valid k.persists⟩

end Warm

def priceOf (C : Clerk V K) (z : Trace V) (D : Data V K) (q : V → ℤ) (κ A B : ℕ)
    (s t : State V K) (cut : V → ℕ) :=
  let N := Fintype.card V
  500*(N+1)+setupT N + C.fees z κ q s + unit κ *
    (N+N+1+size s+rate q (Scan.initial D) s A B + delay D C z s q cut +
      (4*(N+1)+N*(size t-size s)+rate q s t N (N+N)))

end
end FastLDMI.Gliding
