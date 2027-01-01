import FastLDMI.Audit.Pair24.Prefixes
import FastLDMI.Execution.Stored.Active

/-! # Joint alignment for independently supplied observations of the public execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ChargePairs
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open ServiceSteps
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 440000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q : Roster.Transcript n x y K}

variable {w : List (Recording.Datum K)} {v : List Token} {k : List ℕ}
    {o : List (Op n x y K)}

structure Same (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (r : ExecutionLog a test n x y)
    (w : List (Recording.Datum K)) (k : List ℕ) (v : List Token) (o : List (Op n x y K))
    (d : Saved.Script n x y K) : Prop where
  run : Saved.Runs a test J s d
  visible : Recording.visible d = w
  prices : d.map (Saved.price a test n x y) = k
  original : (Roster.tokens a test n x y (Saved.decode test n x y d)).map Token.ticks = k
  movement : Movement.tokens a test n x y (Saved.decode test n x y d) = v
  stream : code (elaborate a test n x y (Saved.decode test n x y d)) = o
  positions : Positions a test n x y w (Roster.tokens a test n x y (Saved.decode test n x y d))
    v (elaborate a test n x y (Saved.decode test n x y d))
  replayed : Exact a test n x y o
  spent : ((replay a test n x y o).map ticks).sum = bill a test n x y o ∧
    bill a test n x y o = Movement.time v
  closed : Movement.time v + Movement.difference v
    (Roster.tokens a test n x y (Saved.decode test n x y d)) = k.sum
  overall : k.sum = r.cost

/-- The four views may be specified independently. It is the scalar recording
that fixes a unique finite description of the saved cells. -/
theorem align (e : Evaluates a test J s r) (hr : Recording.Records a test J t w)
    (hb : Recording.Bill a test n x y w k) (hm : Movement.Runs a test J t v)
    (ho : Emits a test J t o) :
    t = s ∧ ∃! d, Same a test J t r w k v o d := by
  obtain ⟨d,run,vis,pay⟩ := Recording.realize hr hb
  let q := Saved.decode test n x y d
  have g : Roster.Executes a test J t q := run
  have v' : Movement.Runs a test J t (Movement.tokens a test n x y q) := ⟨q,g,rfl⟩
  have o' : Emits a test J t (code (elaborate a test n x y q)) := ⟨_,⟨q,g,rfl⟩,rfl⟩
  have eqv := (Movement.single hm v').2
  have eqo := (single_flat ho o').2
  obtain ⟨eqs,eqk,_⟩ := Saved.exact_cost e run
  have all : k.sum = r.cost := (congrArg List.sum pay).trans eqk.symm
  have b : k = q.map (Roster.charge a test n x y) :=
    pay.trans (Saved.prices (a:=a) (test:=test) (d:=d) rfl)
  have p := Movement.receipt e g
  rw [eqv,eqo]
  refine ⟨eqs,d,⟨run,vis,pay.symm,(roster_fees a test q).trans b.symm,rfl,rfl,
    itemize e g (b ▸ hb),replay_exact _ _ _ _ _ _,?_,p.difference_eq.trans all.symm,all⟩,?_⟩
  · refine ⟨congrArg List.sum (costs _ _ _ _ _ _),?_⟩
    exact (fine_all a test n x y q).2.2.trans (exact_sum a test n x y q)
  · intro d' fd'
    exact Recording.visible_injective (fd'.visible.trans vis.symm)

theorem supplied (hk : IsSkew J) (e : Evaluates a test J s r) :
    ∃ w k v o, Recording.Records a test J s w ∧ Recording.Bill a test n x y w k ∧
      Movement.Runs a test J s v ∧ Emits a test J s o ∧
      ∃! d, Same a test J s r w k v o d := by
  obtain ⟨d,h⟩ := (Saved.evidence hk e).issued
  let q := Saved.decode test n x y d
  have hr : Recording.Records a test J s (Recording.visible d) := ⟨d,h,rfl⟩
  have hb := Recording.priced a test d
  have hm : Movement.Runs a test J s (Movement.tokens a test n x y q) := ⟨q,h,rfl⟩
  have ho : Emits a test J s (code (elaborate a test n x y q)) := ⟨_,⟨q,h,rfl⟩,rfl⟩
  exact ⟨_,_,_,_,hr,hb,hm,ho,(align e hr hb hm ho).2⟩

end
end FastLDMI.ChargePairs
