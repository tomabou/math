import NR15.Tier.UaPairs
import NR15.Tier.UaShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000


open Roll
variable {x x' : Roll.Layer F}

theorem Aligned.walk (w : Aligned x x') (e : ℕ) (b : Replace.Packet F) :
    Collect.walk e x b = Collect.walk e x' b := by
  induction e generalizing x x' b with
  | zero => rfl
  | succ e ih =>
    cases t : Roll.pending x with
    | false =>
      rw [Collect.done t,Collect.done (w.pending.symm.trans t),w.data]
    | true =>
      rw [Collect.step t,Collect.step (w.pending.symm.trans t)]
      simp only [ih w.kids,ih w.tail,Collect.push,w.line,w.pivot,w.data]

theorem Aligned.extract (w : Aligned x x') : Collect.extract x = Collect.extract x' := by
  rw [Collect.extract,Collect.result,w.walk,w.depth]
  simp only [Collect.start,w.data,Collect.extract,Collect.result]

theorem aligned (z : Cabinet F) : Aligned (Roll.layer z) (Roll.layer (smooth z)) :=
  ⟨rfl,rfl,fun _ => scalars _⟩

theorem start (s : Observed.Source n a z) : Observed.Source n a (smooth z) :=
  ⟨s.size,rapid s.rapid,(aligned z).extract ▸ s.organized⟩

theorem trace (n : ℕ) (z : Cabinet F) :
    Observed.stack n z = Observed.stack n (smooth z) := by
  have e : record (Uncut.thin z) = record (Uncut.thin (smooth z)) :=
    (Splitter.strip_extract (Roll.layer z)).trans
      ((aligned z).extract.trans (Splitter.strip_extract (Roll.layer (smooth z))).symm)
  have h : leafPrice n (Uncut.thin z) = leafPrice n (Uncut.thin (smooth z)) := by
    funext i
    exact (old (z.2 i.val) i (currentPin n z i) (evalAt n z.1.1.1.2 i)).symm
  rw [Observed.stack,e,h];rfl

theorem grants (s : Observed.Allowed n a z (Observed.stack n z)) :
    Observed.Allowed n a (smooth z) (Observed.stack n (smooth z)) := by
  rw [← trace]
  refine ⟨s.valid,?_,?_⟩
  · obtain ⟨xs,c,p⟩ := s.uses
    refine ⟨xs,c,?_⟩
    intro i
    have v : SameScalars ((Uncut.thin z).2 i.val) ((Uncut.thin (smooth z)).2 i.val) :=
      ⟨rfl,rfl,fun j e => (scalars (z.2 i.val)).val j e⟩
    rw [← probe v]
    exact p i
  exact s.bound

end NR15.Small.Screen.Glaze
