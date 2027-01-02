import NR15.Root.HiResumed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}


theorem Resting.code_spec (r : Resting t x j) (K : Grid F) :
    (r.body K).code =
      (j+1,(size t,t.record (Station.freshen t x),K),(Station.gridAt t x).2) := rfl

section
variable {V : I → Body F} {A : I → Digit.Frame F} {H : I → Grid F}
    {R : I → ℝ} {Q : I → ℕ}
local notation "U" => (fun i => Body.code (V i))
local notation "T" => (fun i => Body.t (V i))
local notation "W" => (fun i => Station.freshen (T i) (A i))
local notation "G" => (fun i => Station.gridAt (T i) (A i))

theorem repack (r : ∀ i, Resting (T i) (A i) (V i).j) (b : Budget R)
    (p : Paced F U (fun i => Digit.bare (W i)) R Q)
    (h : Paced F U H R Q)
    (s : Paced F U (fun i => (G i).2) R Q) :
    Paced F U (fun i => ((r i).body (H i)).code) R Q := by
  have g := Paid.input (F:=F) (a:=U) («T»:=R)
  have k := (g.fst.thenFixed (Fixed.var.inc (.num 1)) b).paced Q
  have u := (g.snd.fst.snd.fst.fst).paced Q
  refine (k.pair (((g.snd.fst.fst.paced Q).pair ((u.pair p).pair h)).pair s)).congr ?_
  intro i
  exact ((r i).code_spec (H i)).symm

end
end Glide
end NR15.Root.High
