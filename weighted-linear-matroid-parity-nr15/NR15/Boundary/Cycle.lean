import NR15.Boundary.Paid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

/-- Committing all pending components at a width boundary can replace
a hidden witness. The exchange has unchanged amount, live set and tree. -/
structure Same (t : Stage F) (V W : t.Snapshot) : Prop where
  live : V.live = W.live
  amount : V.amount t.charge = W.amount t.charge
  marks : V.marks = W.marks
  nodes : V.vertices = W.vertices
  dual : V.dual = W.dual

theorem Same.id (t : Stage F) (V : t.Snapshot) : Same t V V :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Same.drop {U : t.Snapshot} (a : Same t U V) (q : Drop t V W) : Drop t U W := by
  obtain ⟨v,e,m,s,y,p⟩ := extract (t:=t) q rfl
  exact .shrink v (a.amount.trans e) (a.marks.trans m) (s.trans a.live.symm.subset)
    (by rw [a.nodes];exact y) (by rw [a.nodes];exact p)

theorem physical_size (v : V.valid t.array.matrix t.charge) (a : 0 < f) :
    V.chosen.card ≤ f*radius t*radius t := by
  have z := v.basis.2
  refine le_trans (by omega : V.chosen.card ≤ t.rows) ((radius_bound t).1.trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ a)

def refresh (p : 0 < δ) (t : Stage F) (u : Port.Data F) :=
  Port.start t (short p t (Port.finish t u))

def current (p : 0 < δ) (t : Stage F) (u : Port.Data F) :=
  t.read (short p t (Port.finish t u))

structure Retry (t : Stage F) (V : t.Snapshot) (u : Port.Data F) (n : ℕ) : Prop where
  commit : ∃ W S₀, Port.Ready t W S₀ u ∧ Same t V W ∧ Idle t W
  tiny : V.live.card ≤ n*radius t
  special : special t u.2 = true

structure End (t : Stage F) (V : t.Snapshot) (u : Port.Data F) : Prop where
  ready : Port.Ready t V V.live u
  sorted : Port.Ordered u

variable (p : 0 < δ) (g : Retry t V u n)
include g

theorem Retry.ends :
    End t (current p t u) (refresh p t u) ∧ Drop t V (current p t u) := by
  obtain ⟨W,S₀,y,a,w⟩ := g.commit
  obtain ⟨r,c⟩ := step p w y g.special
  exact ⟨⟨(Port.depart c).1,(Port.depart c).2⟩,a.drop r⟩

theorem Retry.rule (a : 0 < f) (b : X.card ≤ f*radius t*radius t) :
    Mid.Next t f V X (current p t u) (current p t u).chosen (radius t*radius t*radius t) := by
  have e := (g.ends p).2
  exact e.next b (physical_size (t:=t) (extract (t:=t) e rfl).1 a)


end NR15.Boundary
