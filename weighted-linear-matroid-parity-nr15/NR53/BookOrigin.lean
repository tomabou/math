import NR53.BookRoot
import NR53.GroupFixed
import NR53.BookBudget

/-! At a root with at least one endpoint, the ordinary support is substituted without any change to the prescribed singletons. -/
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
variable {w : Directory F J} {n : J}
    {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
    {S : Set H} {π σ : Fin (size (w.arg n)) → ℤ} {T : Finset U}
    {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}
variable {Z : Finset (Fin (size (w.arg n)))} {B : H → Set (Fin (count (w.arg n)))}
    {A : Form F (Fin (size (w.arg n)) → F)} {cost : Fin (count (w.arg n)) → ℤ}

theorem top [Nonempty (Main Z ↥T)]
    (h : RootFit (sheet (w.arg n)) R S Z T (input (w.arg n)).data)
    (t : Typed (sheet (w.arg n)) R S π σ)
    (e : root (w.arg n) = true) (q : ∀ i < size (w.arg n), (selector (w.arg n) i).1 = 0)
    (p : Groups.Prices R S π σ A Q cost B)
    (links : Edges w (w.arg n) (w.zone n) (w.ref n) R S π σ Q)
    (r : w.claim n = Groups.Result Q S Z π σ A cost) : Nonempty (Node w n) := by
  classical
  have ty : Typed (slate (w.arg n)) R S π σ := typed t
  refine ⟨⟨↥T,targets R T π σ Q,tips R T,?_,links.connected h.inside⟩⟩
  rw [r]
  exact (root_table h e q).job ty p _

end

/-! A single program for arbitrary trees of physical pages. Its hypotheses concern initial scalar arrays, child identities and smaller regions. They contain no predicates on the answers of the heavy selector or adaptive substitution procedure. -/
section

inductive Origin (w : Directory F J) (n : J) : Prop where
  | sub
      {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
      {π σ : Fin (size (w.arg n)) → ℤ}
      {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}
      [Fintype U] {G : R.Resolution} {k : H}
      {pin : Fin (size (w.arg n))} {c g : ℤ}
      {A : Form F (Fin (size (w.arg n)) → F)} {v : Fin (size (w.arg n)) → F}
      {d : Fan (Fin (size (w.arg n))) (Fin (input (w.arg n)).count) (Fin (input (w.arg n)).h)}
      {f : Fin (input (w.arg n)).p × Bool → Fin (size (w.arg n))}
      {ι : Fin (input (w.arg n)).p ⊕ Fin (input (w.arg n)).h → Fin (size (w.arg n))}
      
      (l : Parts (w.arg n) (R.inputRow (G.row k)) {j | G.together k j} d f ι)
      (t : Typed (sheet (w.arg n)) R {j | G.together k j} π σ)
      (e : G.full k) (m : G.row k pin ≠ 0)
      (q : Query π σ pin {j | G.together k (R.ofAxis j)} c g (atN (size (w.arg n)) (w.arg n).2))
      (blank : ∀ j, G.together k j → Q j ∅ 0 0 1 1)
      (links : Selected w (w.arg n) (w.zone n) (w.ref n) R {j | G.together k j} π σ Q (G.row k))
      (p : pivot (w.arg n) = pin.val)
      (r : w.claim n = Groups.claim G k pin v A Q (atN (size (w.arg n)) (w.arg n).2)) :
      Origin w n
  | root
      {U H : Type} {D : Skew.Family F (Fin (size (w.arg n))) U} {R : Hubs D H}
      {S : Set H} {π σ : Fin (size (w.arg n)) → ℤ} {T : Finset U}
      {Q : H → Tagged F (Fin (size (w.arg n))) (Fin (count (w.arg n)))}
      {Z : Finset (Fin (size (w.arg n)))} {B : H → Set (Fin (count (w.arg n)))}
      {A : Form F (Fin (size (w.arg n)) → F)} {cost : Fin (count (w.arg n)) → ℤ}
      [Nonempty (Main Z ↥T)]
      (h : RootFit (sheet (w.arg n)) R S Z T (input (w.arg n)).data)
      (t : Typed (sheet (w.arg n)) R S π σ)
      (e : root (w.arg n) = true) (q : ∀ i < size (w.arg n), (selector (w.arg n) i).1 = 0)
      (p : Groups.Prices R S π σ A Q cost B)
      (links : Edges w (w.arg n) (w.zone n) (w.ref n) R S π σ Q)
      (r : w.claim n = Groups.Result Q S Z π σ A cost) : Origin w n

theorem Origin.node {w : Directory F J} {n : J} (h : Origin w n) :
    Nonempty (Node w n) := by
  cases h with
  | sub l t e m q b k p r => exact internal l t e m q b k p r
  | root h t e q p k r => exact top h t e q p k r

universe u

theorem recovery (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (p : Code F (Argument F) (Return F)) (C : ℕ),
      ∀ (J : Type u) (w : Directory F J),
        (∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i)) → (∀ i, Origin w i) →
        ∀ i, ∃! y : Return F × ℕ, Returns p (w.raw i) y.1 y.2 ∧ w.claim i y.1 ∧
          (y.2:ℝ) ≤ C * target δ (w.zone i).m (w.zone i).N := by
  obtain ⟨p,C,r⟩ := program.{u} F e
  refine ⟨p,C,fun J w h n => ?_⟩
  exact r J w (w.legal_of h (fun i => (n i).node)) (fun i => (n i).node.some)

end

/-! The root with no virtual pair and no singleton returns the empty support. An internal test is always sent to its page. -/
section

def blank (F : Type) [Field F] : Return F := (0,fun _ => 0,Pool.noneChosen)

def enter (a : Argument F) := !(root a) || flagged (size a) (sheet a).used

omit [DecidableEq F] in
theorem empty_result {H : Type} {N p : ℕ} {S : Set H} {π σ : Fin N → ℤ}
    {A : Form F (Fin N → F)} {cost : Fin p → ℤ} {Q : H → Tagged F (Fin N) (Fin p)} :
    Groups.Result Q S ∅ π σ A cost (blank F) := by
  have e : Pool.chosen p (blank F).2.2 = ∅ := by ext; simp [blank,Pool.noneChosen]
  simp only [Groups.Result,e,sum_empty,neg_zero,true_and]
  refine ⟨1,1,Use.empty _,?_⟩
  simp [fixedAxes,word]

theorem Origin.live {w : Directory F J} {n : J} (h : Origin w n) :
    enter (w.arg n) = true := by
  cases h with
  | sub l _ _ _ _ _ _ _ _ => simp [enter,l.internal]
  | @root U H D R S π σ T Q Z B A cost nz t _ _ _ _ _ _ =>
    obtain ⟨i⟩ := nz
    let x := injectPorts R Z T i
    rw [enter,Bool.or_eq_true,flagged_iff]
    exact .inr ⟨_,x.isLt,(t.used x).mpr ⟨i,rfl⟩⟩

theorem paid_enter : Paid F (fun a : Argument F => a) enter (fun a => (size a:ℝ)+1) := by
  have t : Budget (fun a : Argument F => (size a:ℝ)+1) := fun _ => by simp
  have r : Fixed F (fun a : Argument F => !(root a)) := (fixed_page Fixed.var).fst.snd.snd.neg
  have v : Fixed F (fun a : Argument F × ℕ => (sheet a.1).used a.2) :=
    ((fixed_sheet Fixed.left).snd.get Fixed.right).fst.fst
  exact ((r.paid _ t).pair ((fixed_size Fixed.var).flagged v (fun a => a) t
    (fun _ => by simp))).thenFixed (Fixed.left.either Fixed.right) t

end

end Book

end NR53.Recovery
