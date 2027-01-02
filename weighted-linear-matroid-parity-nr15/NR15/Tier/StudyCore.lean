import NR15.Tier.StudyExtract
/-! Combined executable query, followed by decompression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Wedge.Recover
open NR15.Root.Tags NR15.Flag.Ordered NR15.Root.DNS.Spine NR15.Run
open NR15.Root.Flag (Sequence LexNormal)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable {d : Family e}
  (v : Crown.Valid d e.d.R (arrival t x a) e.Q)
  (r : e.Registered)
  {A : Sequence (Crown.Cells d) F}
  {ι : Crown.Cells d → ℕ} {B : Crown.Output F}
  (s₀ : Crown.Stored d e.d.R (arrival t x a) ι B)
  {N : ℕ} {Z₀ : ℝ}
local notation "χ" => Crown.ink d e.d.R (Front.paint b.n (Prod.fst (Prod.fst (arrival t x a))))

abbrev Charge (F : Type) := ℕ × Crown.Output F × ℕ
def ask (x : Charge F) := Top.question x.2.1 x.2.2
def Core (γ : OA.Service F) : Row (Charge F) SignedTerminal.Output :=
  fun x y t => 1 ≤ t ∧ ∃ o u, OA.Inspect γ (ask x) o u ∧ u ≤ t ∧
    Decode.PassAll (x.1,x.2.1.2.2,o) y t

variable {γ : OA.Service F}

theorem pay_core (g : Bill F γ) : Bill F (Core γ) := by
  apply Bill.uniform
  intro J x y t h
  have b : Budget t := fun i => (h i).1
  choose o c q v p using fun i => (h i).2
  have u : Paid F x o t :=
    ((show Fixed F (ask (F:=F)) by unfold ask; circuit).paid x b).seq
      (((OA.pay_inspect g).paid q).mono v)
  have t₀ := (Fixed.var.fst.paid x b).pair ((Fixed.var.snd.fst.snd.snd.paid x b).pair u)
  exact t₀.seq (Decode.pay_decode.paid p)

include v r s₀

theorem core (y : e.Feedback) (w : 1 ≤ Z₀) (k : ∀ i, ι i < N)
    (g : OA.Engine γ (span t) Z₀) :
    ∃ Y, Core γ (t.x.pairs,B,N) Y (budget t Z₀) ∧
      ∃ key : Selection t.pairs → ℤ, Exterior.Price key ∧
        (∀ K L, key K < key L → charge t x K ≤ charge t x L) ∧
        Decode.Lists t.x.pairs (Decode.project t.x.pairs (Phase.extra t.a)
          (greedy F y.shown key)) Y := by
  have h := Top.problem v e.d.stack s₀ (stars v r) k
  obtain ⟨o,A,i,lex,f,z⟩ := OA.inspect g h (counts v r).1 w
  obtain ⟨d,j⟩ := extract v r s₀ y lex f z w
  exact ⟨_,⟨budget_one t w,o,_,i,bill v r w,d⟩,j⟩

end NR15.Tier.Study.Witness.Endpoint
