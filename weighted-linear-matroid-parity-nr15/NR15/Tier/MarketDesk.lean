import NR15.Tier.MarketParts
import NR15.Tier.OddTiers
import NR15.Root.Rescale
import NR15.Root.ColorTable

/-! Proof data about one frame. No component of the proof data
is used as an input to a program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev warehouse (x : Frame F) := x.1.2.2.1.1
def stock (x : Frame F) (u : Input F) : Book F :=
  (x.1.1.1,x.1.2.2.1.2.2,Digit.weights x u,run (cabinet (warehouse x)))

structure Desk (F : Type) [Field F] [DecidableEq F] where
  t : Stage F
  x : Frame F
  opened : Opened t.array.matrix t.charge (t.read x) x
  sums : Sums x
  n : ℕ
  U : Type
  H : Type
  [fu : Fintype U]
  [fh : Fintype H]
  D : Family F (Fin n) U
  R : Hubs D H
  P : H → FamilyOut F (Fin n)
  f : Fin n → Prop
  m : Fin n → Fin n
  g : ↥(t.read x).live → Fin n
  τ : Reprice.Task (Ordinary.Name t.pairs (t.read x).live) n
  C : Matrix (Fin n) (Fin n) F
  s : Fin n → ℤ
  q : Branched.Source t.array.matrix (markedCost t.charge (t.read x).marks)
    (t.read x).chosen (t.read x).live τ C s (warehouse x)
  c : Branched.Chart t.array.matrix (markedCost t.charge (t.read x).marks)
    (t.read x).chosen (t.read x).live (t.read x).dual (warehouse x) R P f m g
  correct : Correct (stock x t.array) q
  K : Matrix (Fin n) (Fin n) F
  u : Fin n → Fin n → F
  W : Fin n → Fin n → F
  source : Wire.Reader.Source (cabinet (warehouse x)) (Recording.label τ) C u
  computed : Wire.Reader.Computed (cabinet (warehouse x)) (Recording.label τ) C u K W
  shelved : Wire.Reader.Shelved (cabinet (warehouse x)) (Recording.label τ) C
  raw : Pillar R f → Selection t.pairs → Channel F (Fin n)
  deployed : Deployed q c raw
  captured : Origin.Captured R f (evalAt n (warehouse x).1.1.2)
    (pairFee (t.read x).chosen (markedCost t.charge (t.read x).marks)) (position q c) raw τ computed.alt W

attribute [instance] Desk.fu Desk.fh

theorem assembled {t : Stage F} {x : Frame F} (a : Opened t.array.matrix t.charge (t.read x) x)
    (b : Sums x) : ∃ d : Desk F, d.t = t ∧ d.x = x := by
  obtain ⟨n,τ,C,s,q,v,_,h⟩ := a.full.shared
  obtain ⟨N,U,H,u',h',D,R,P,f,m,g,c⟩ := a.full.ready
  have y : N = n := c.length.symm.trans q.filed.length
  subst N
  obtain ⟨l,u,K,W,src,w⟩ := Wire.Reader.frame q c h.pair a.ordered b
  obtain ⟨raw,q',d'⟩ := Origin.deploy q c a.unique src w
  have j : Correct (stock x t.array) q := by
    refine ⟨v.names,v.mask.pair,t.read_charge x,rfl,?_⟩
    intro i k
    have y : s ((layout τ).leg (i,k)) = s ((layout τ).leg (i,false)) := by
      cases k
      · rfl
      exact (h.pair i).symm
    have t' := a.sides i
    rw [v.names.tip] at t'
    rw [y,← h.axes]
    simp only [shades,signs,t',basisSide]
  exact ⟨⟨t,x,a,b,n,U,H,D,R,P,f,m,g,τ,C,s,q,c,j,K,u,W,src,w,l,raw,q',d'⟩,rfl,rfl⟩

namespace Desk
variable (d : Desk F)
abbrev J := Pillar d.R d.f
abbrev O := position d.q d.c
abbrev book := stock d.x d.t.array
abbrev box (i : d.J) := lot d.t.pairs d.book i
abbrev pick (i : d.J) := put d.t.pairs d.book (key i)
abbrev lift (i : d.J) := link d.τ d.book (key i)
abbrev part (i : d.J) := d.correct.parcel d.c i

def localize (i : d.J) : Cell F :=
  ⟨d.box i,d.n,cabinet (warehouse d.x),Recording.label d.τ,pivot i,d.lift i,
    d.C,d.K,d.u,d.W,fun V => d.raw i (V.map (d.pick i)),
    d.correct.site d.c i,d.source,d.computed,d.shelved,
    (d.part i).screen d.deployed.pure d.captured⟩

end Desk
end NR15.Tier.Market
