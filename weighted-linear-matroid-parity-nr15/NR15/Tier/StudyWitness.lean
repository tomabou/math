import NR15.Tier.StudyLeg
import NR15.Tier.StudyRecord

/-! A common physical witness of a completed digit. Both the
terminal field book and the exposed table are derived from this
specific frame and its actual pair order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit
open NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

abbrev take (t : Stage F) (x : Digit.Frame F) := (t.read x).chosen
abbrev costAt (t : Stage F) (x : Digit.Frame F) := markedCost t.charge (t.read x).marks

theorem Completed.full (u : Completed t x) :
    Full t.array.matrix (costAt t x) (t.read x).dual (take t x) ∅ x.1.1 x.1.2.2.1 x.1.2.2.2 := by
  have h := u.openFrame.full
  rw [u.empty] at h
  exact h

theorem Completed.tracks (u : Completed t x) :
    Chart.Tracks t.array.matrix (take t x) ∅ x.1.2.2.1 x.2.2 := by
  have h := u.openFrame.tracks
  rw [u.empty] at h
  exact h

structure Witness (t : Stage F) (x : Digit.Frame F) where
  cert : Completed t x
  n : ℕ
  τ : Reprice.Task (Ordinary.Name t.pairs (∅ : Selection t.rows)) n
  A : Matrix (Fin n) (Fin n) F
  s : Fin n → ℤ
  q : Branched.Source t.array.matrix (costAt t x) (take t x) ∅ τ A s (depot x)
  env : Holds t.array.matrix (costAt t x) (t.read x).dual (take t x) ∅
    (layout τ) (Digit.height x) (addr x) x.1.1 x.1.2.2.1.2.1
  sync : InSync (layout τ) A s x.1.2.2.1.2.1
  U : Type
  H : Type
  [fu : Fintype U]
  [fh : Fintype H]
  D : Family F (Fin n) U
  R : Hubs D H
  P : H → Wedge.FamilyOut F (Fin n)
  f : Fin n → Prop
  m : Fin n → Fin n
  g : ↥(∅ : Selection t.rows) → Fin n
  c : Branched.Chart t.array.matrix (costAt t x) (take t x) ∅ (t.read x).dual
    (depot x) R P f m g

attribute [instance] Witness.fu Witness.fh

theorem Completed.witness (u : Completed t x) : Nonempty (Witness t x) := by
  obtain ⟨n,τ,A,s,q,v,_,h⟩ := u.full.shared
  obtain ⟨N,U,H,u',h',D,R,P,f,m,g,c⟩ := u.full.ready
  have y : N = n := c.length.symm.trans q.filed.length
  subst N
  exact ⟨⟨u,n,τ,A,s,q,v,h,U,H,D,R,P,f,m,g,c⟩⟩

namespace Witness
variable (b : Witness t x)

abbrev legs := allLegs b.τ
abbrev label := Recording.label b.τ
abbrev mate := (layout b.τ).peer
abbrev B := b.A.submatrix b.legs b.legs

theorem old : Phys.Represents t.array.matrix (take t x) b.legs b.label b.A b.s :=
  Terminal.source b.q b.env.names b.sync b.cert.openFrame.sides

theorem alt : Alt b.B := b.q.base.alt.pull b.legs

theorem same : SameSide (take t x) b.B := by
  obtain ⟨C,side,_,y,_⟩ := b.env.form
  have e : C = b.A := (Branched.same_board y).symm.trans b.sync.fields
  subst C
  intro i k q
  by_contra z
  have l := y.graded (b.legs i) (b.legs k) z
  have u : b.s (b.legs i) = b.s (b.legs k) := by
    refine (b.old.side i).trans ((show basisSide (take t x) i = basisSide (take t x) k from ?_).trans (b.old.side k).symm)
    unfold basisSide
    exact if_congr q rfl rfl
  rw [← b.sync.axes] at u
  simp only [shades,signs,y.color,l] at u
  cases v : side (b.legs i) <;> simp [v] at u

theorem represented :
    ∃ U : Chart.Change F t.pairs, Chart.Shows x.2.2 U ∧
      Chart.Represents (Chart.rewriteMat t.array.matrix U) (take t x) b.B := by
  obtain ⟨U,q,w⟩ := b.cert.tracks
  have h := w b.n b.q.filed.length.symm _ b.env.names
  rw [b.sync.fields] at h
  exact ⟨U,q,h.endAt⟩

end Witness
end NR15.Tier.Study
