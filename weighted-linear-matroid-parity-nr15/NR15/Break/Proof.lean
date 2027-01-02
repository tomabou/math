import NR15.Break.Face
import NR15.Flag.EpochFare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Break


open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Flag.Aux NR53.Phys.Bands
open NR15.Tier NR15.Tier.Market NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux.Epoch NR15.Root.High
open Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r k b c : ℕ}
  {d e : Market.Desk F} {t : Digit.Stage F} {s : Digit.Frame F}
  {a : Layout t.pairs (t.read s).live n} {p : Size}
  {u : Log} {out : Table F → Table F} {ok : Table F → Prop}
set_option maxHeartbeats 600000

def Follows (d e : Face F) (u : Log) (out : Table F → Table F) (ok : Table F → Prop)
    (n : ℕ) (p : Size) (m : ℕ) : Prop :=
  ∃ (σ : Fin d.n → Fin e.n) (L : (Fin d.n → F) →ₗ[F] (Fin e.n → F))
      (J : Selection d.t.pairs) (S : Selection d.t.rows),
    let x := d.t.read d.s
    let Z := d.a.domain J S
    Tight d.t.array.matrix (markedCost d.t.charge x.marks) x.dual x.chosen x.live
      (x.chosen ∆ J) S ∧
    Retained d.tree e.tree u σ Z ∧
    (∀ l : Fin d.t.pairs, ∀ b, ∃ j : Fin e.t.pairs, j.val = l.val ∧
      σ (d.a.leg (l,b)) = e.a.leg (j,b)) ∧
    (∀ i, survives d.tree u i → L (axis F i) = axis F (σ i)) ∧
    (∀ Y π, Stored d.C d.rank Y π → Supported π Y (Set.range d.a.leg \ Z) →
      Updated e.C e.rank L Y π (out π) ∧ ok π) ∧
    #J = n ∧ losses (total p) (NR15.Flag.Aux.Epoch.rank p) d.tree u Z ≤ m

structure Certificate (w : Change d e) (u : Log) (out : Table F → Table F) (ok : Table F → Prop)
    (n : ℕ) (p : Size) (m : ℕ) : Prop where
  log : w.log = u
  valid : w.Valid
  bill : w.flips.card = n
  loss : w.waste p ≤ m
  send : ∀ k Y π, Printed k p w Y π → Shifted w Y π (out π) ∧ ok π

theorem certify (q : Follows (data d) (data e) u out ok n p m) :
    ∃ w : Change d e, Certificate w u out ok n p m := by
  obtain ⟨σ,L,J,S,h,v,y,a,c,g,k⟩ := q
  exact ⟨⟨u,σ,L,J,S⟩,rfl,⟨h,v,fun i b _ => y i b,a⟩,g,k,
    fun _ _ _ z => c _ _ z.stored z.support⟩


end NR15.Break
