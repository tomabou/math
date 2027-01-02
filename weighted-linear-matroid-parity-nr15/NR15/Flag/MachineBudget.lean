import NR15.Flag.MachineAfter
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Machine
variable {X Y : State F} {ρ : Table F}
open Parameters DeskPay
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → State F}
    {A : ∀ i, Change (D i) (E i)}
    (v : ∀ i, permit ok pos c (P i) (A i) (G i) (H i) (L i))

def input (p : Size) (a : Change d e) (K K' : Grid F) (X : State F) :=
  (data p d K,data p e K',a.log,X)

theorem identify (b : Budget T) :
    Paid F (fun i => input (P i) (A i) (G i) (H i) (L i))
      (fun i => survey (A i) (v i).old) T := by
  let m := fun i => input (P i) (A i) (G i) (H i) (L i)
  have h := (Fixed.var (F:=F)).paid m b
  exact (h.fst.seq (parse D G b P)).pair ((h.snd.fst.seq (parse E H b P)).pair
    (h.snd.snd.fst.pair (h.snd.snd.snd.congr (fun i => (view (v i).2.2.2).symm))))

include v
theorem pay_drop :
    Paid F (fun i => input (P i) (A i) (G i) (H i) (L i))
      (fun i => (before ok pos c (P i) (A i) (G i) (H i) (L i)).1)
      (fun i => (before ok pos c (P i) (A i) (G i) (H i) (L i)).2.2) := by
  let W := fun i => (before ok pos c (P i) (A i) (G i) (H i) (L i)).2.2
  have h (i) : W i = expense c (P i) + (v i).old.cost (A i) := by
    unfold W
    rw [(v i).first]
  have g : ∀ i, Fund c (P i) (W i) := fun i => ⟨(v i).1.toSized,by
    rw [h]
    exact le_add_of_nonneg_right (zero_le_one.trans ((v i).old.D.one _ _))⟩
  have b (i) : (v i).old.cost (A i) ≤ W i := by
    rw [h]
    exact le_add_of_nonneg_left (zero_le_one.trans (positive (v i).1.toSized))
  exact (identify v (budget g)).seq
    ((printed g (fun i => (v i).prune) b).congr (fun i => by rw [(v i).first]))

theorem pay_grow {R : I → Table F} (s : ∀ i, (v i).fresh (R i)) :
    Paid F (fun i => (input (P i) (A i) (G i) (H i) (L i),R i))
      (fun i => (after ok pos c (P i) (A i) (G i) (H i) (L i) (R i)).1)
      (fun i => (after ok pos c (P i) (A i) (G i) (H i) (L i) (R i)).2) := by
  let W := fun i => (after ok pos c (P i) (A i) (G i) (H i) (L i) (R i)).2
  choose U z w using fun i => (v i).second (s i)
  let q := fun i => Prune.price (u:=(v i).old) (a:=A i) (U i)
  have h (i) : W i = expense c (P i) + (v i).old.cost (A i) + q i := congrArg Prod.snd (w i)
  have j (i) : 0 ≤ q i := zero_le_one.trans ((U i).D.one _ _)
  have g : ∀ i, Fund c (P i) (W i) := fun i => ⟨(v i).1.toSized,by
    rw [h]
    exact le_trans (le_add_of_nonneg_right (zero_le_one.trans ((v i).old.D.one _ _)))
      (le_add_of_nonneg_right (j i))⟩
  have b (i) : (v i).old.cost (A i) ≤ W i := by
    rw [h]
    exact le_trans (le_add_of_nonneg_left (zero_le_one.trans (positive (v i).1.toSized)))
      (le_add_of_nonneg_right (j i))
  have r (i) : q i ≤ W i := by
    rw [h];exact le_add_of_nonneg_left (zero_le_one.trans (v i).wages)
  have y := (Fixed.var (F:=F)).paid
    (fun i => (input (P i) (A i) (G i) (H i) (L i),R i)) (budget g)
  exact ((y.fst.seq (identify v (budget g))).pair y.snd).seq
    ((pay_new g (fun i => (v i).prune) b z r).congr
      (fun i => (congrArg Prod.fst (w i)).symm))
end Machine
end NR15.Flag.Aux.Epoch
