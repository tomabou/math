import NR15.Flag.RibbonLists

/-! All auxiliary metadata for a pivot-only update can be
assembled with a constant number of fixed instructions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h b w r o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {P : Menu} {x : Input F}
    (g : Set.InjOn (name P.1) (range (Bundle.count P.1)))
    (below : ∀ i < Bundle.count P.1, name P.1 i < n)


def pack (z : Ribbon.Input F × Lists F) : Rotor.Frame F :=
  let c : Script.Act F := (z.2.1,fun _ => (0,0),probe F 0)
  let v : Roster.Board F :=
    (((z.1.1.1.1,table z.1.1.1 z.2.2.2,fun _ _ => 0,zeroes.2,zeroes.2),
      zeroes),zeroes,zeroes.2,fun _ => 0)
  let a := z.1
  let t : Lane.Meta F := (v,a.2.2.1,a.2.2.2.1,0,a.2.2.2.2)
  (c,(t,z.2.2.1,fun _ _ => 0,fun _ => 0),probe F a.2.1)

theorem assemble : Fixed F (@pack F _) := by
  unfold pack
  circuit

theorem paid_make {a : ι → Ribbon.Input F}
    (t : Budget T) (u : ∀ i, (Bundle.count (a i).1.1:ℝ) ≤ T i) :
    Paid F a (Ribbon.make ∘ a) T := by
  have w := (Paid.input (F:=F) (a:=a) (T:=T)).fst.seq (paid t u)
  exact (Paid.input.pair w).seq (assemble.paid _ t)

end NR15.Flag.Ribbon


