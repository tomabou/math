import NR53.BookJob
import NR53.PinsDirect

/-! The link record for an ordinary pair stores its original two identifiers. An internal link must refer to the page for the original named family, for every admissible probe. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins

section
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {u : U} {T : Finset U} {w : Directory F J} {z : Region} {ref : ℕ → Option z.H}

def group (R : Hubs D H) (k : H) := {i | R.ofAxis i = k}

def Leaf (a : Argument F) {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H)
    (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a))) (u : U) :=
  ∃ m : Fin (count a),
    link a (R.hub (R.tag u)).val = (false,m.val,(R.tip u).val) ∧
    (∀ i ∈ group R (R.tag u), i ≠ R.hub (R.tag u) → i = R.tip u) ∧
    Direct (Q (R.tag u)) m (group R (R.tag u)) ∧
    Realizes π σ (forget (Q (R.tag u))) (stars F (R.hub (R.tag u)) (group R (R.tag u)))

def Descent (w : Directory F J) (a : Argument F) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a)))
    (u : U) (part : Region) :=
  let h := R.tag u
  Realizes π σ (forget (Q h)) (stars F (R.hub h) (group R h)) ∧
    ∀ v, Query π σ (R.hub h) (group R h) (π (R.tip u)) (σ (R.tip u)) (atN (size a) v) →
      ∃ j, w.raw j = pass a (R.hub h).val v ∧ w.zone j = part ∧
        ∀ y, w.claim j y → Shot (Q h (Pool.chosen (count a) y.2.2))
          (R.hub h) (atN (size a) v) y.1 (atN (size a) y.2.1)

structure Edges (w : Directory F J) (a : Argument F) (z : Region) (ref : ℕ → Option z.H)
    {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H) (S : Set H)
    (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a))) : Prop where
  odd : ∀ i, σ i % 2 = 1
  nodes : ∀ u, R.tag u ∈ S →
    match ref (R.tip u).val with
    | none => Leaf a R π σ Q u
    | some v => Descent w a R π σ Q u (z.atNode v)

omit [DecidableEq F] in
theorem at_leaf (l : Leaf a R π σ Q u) (_o : ∀ i, σ i % 2 = 1)
    (e : u ∈ T) (v : Mem F)
    (q : Pins.test (targets R T π σ Q) ⟨u,e⟩ v) :
    let b := pass a (R.hub (R.tag u)).val v
    branch b = false ∧ returned (targets R T π σ Q) ⟨u,e⟩ v (Labels.terminal b) := by
  obtain ⟨m,h,t,d,y⟩ := l
  constructor
  · change (link a (R.hub (R.tag u)).val).1 = false
    rw [h]
  · apply Pins.direct (Q:=Q (R.tag u)) (a:=pass a (R.hub (R.tag u)).val v) q m (R.tip u)
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2) h
    · exact t
    · exact d
    · exact y
    · exact R.own _
    · exact fun _ => rfl

end

/-! The child interface follows from the links on the original groups for every selected support. -/
section
variable {w : Directory F J} {n : J}
    {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
    {S : Set H} {π σ : Fin (size (w.arg n)) → ℤ} {T : Finset U}
    {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}

theorem Edges.connected
    (h : Edges w (w.arg n) (w.zone n) (w.ref n) R S π σ Q)
    (t : Wedge.confined R S T) :
    Connected w n (targets R T π σ Q) (tips R T) := by
  intro k v q
  have e := h.nodes k.val (t _ k.property)
  dsimp only [tips,targets] at *
  generalize w.ref n (R.tip k.val).val = m at e ⊢
  cases m
  · exact at_leaf e h.odd k.property v q
  obtain ⟨j,g,p,l⟩ := e.2 v q
  refine ⟨j,g,p,fun y b => ?_⟩
  exact Pins.from_shot q (l y b) e.1 (fun _ => rfl)

end

end Book

end NR53.Recovery
