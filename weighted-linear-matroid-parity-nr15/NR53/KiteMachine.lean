import NR53.CormorantAvailable
import NR53.PackResult

/-! A fixed set of ordinary, recovery and relabelling programs. None takes the size of the final mask as a parameter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Extract
section
open Finset Book NR53.Recovery.Labels Ordinary Packing NR53.Interval Branched.Rescan.Period
variable {F : Type} [Field F] [DecidableEq F] {k n m W j : ℕ} {δ β : ℝ}

structure Machine (F : Type) [Field F] [DecidableEq F] (k : ℕ) (δ : ℝ) where
  small : Solver F
  top : Code F (Book.Pair F) (Labels.Return F)
  find : Code F (Request F) Answer
  prepare : Code F (Command F) (Extract.Job F)
  decode : Code F (KeyData × Output F) Answer
  smallC : ℕ
  topC : ℕ
  findC : ℕ
  prepareC : ℕ
  decodeC : ℕ
  handles : HandlesTime δ small smallC
  root : Book.certify δ small top topC
  exact : ∀ r n, Allowed r n → (find.run r).1 = resolve k r ∧
    ((find.run r).2:ℝ) ≤ findC * charge k δ r n
  front : ∀ a, (prepare.run a).1 = makeJob a ∧
    ((prepare.run a).2:ℝ) ≤ prepareC * startTime a
  back : ∀ b v, (decode.run (b,v)).1 = result b v ∧
    ((decode.run (b,v)).2:ℝ) ≤ decodeC * ((b.1.1:ℝ)+b.1.2+1)

theorem Machine.exists_of_pos (F : Type) [Field F] [DecidableEq F]
    (k : ℕ) (e : 0 < δ) : Nonempty (Machine F k δ) := by
  obtain ⟨p,l,t,K,h,q⟩ := top_program F e
  obtain ⟨s,M,g⟩ := search F k e
  obtain ⟨d,J,a⟩ := pay_job (F:=F)
  obtain ⟨b,H,u⟩ := decode_cost (F:=F)
  exact ⟨⟨p,t,s,d,b,l,K,M,J,H,h,q,g,a,u⟩⟩

end

/-! Count unconsumed singletons relative to all feasible mixtures of the exposed stars. This does not depend on the number of virtual labels. -/
section
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N} {o : x.Index d} {T : Finset U} {L : ℕ}
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}
open NR53.Interval Substitute.Pool
variable {M : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
  {k n : ℕ} {p : Machine F k δ} {r : ℕ} {I : Selection r}
  {u₁ : ↥I → Fin N} {e : ↥I ≃ ↥(loose x.r x.k)}

def Achievable (R : Hubs D H) (S : Set H) (u₁ : ↥I → Fin N) (T : Selection r) :=
  ∃ v, Mix (virtuals R) S v ∧ testAxes (matrixForm D.form) (removed u₁ T) v ≠ 0

def Minimal (R : Hubs D H) (S : Set H) (u₁ : ↥I → Fin N) (T : Selection r) :=
  ∀ T' ⊆ I, Achievable R S u₁ T' → T.card ≤ T'.card

theorem minimal [Fintype U] (h : Allocation R S a ι)
    (g : ∀ i, singlesAt a (e i) = u₁ i) (v : Loom.BestRoot a D.B y) :
    Minimal R S u₁ (carry e.symm (x.left y)) := by
  intro T g₀ f
  have z := v.2.2.2 _ (h.possible g f)
  rwa [carry_count g₀,← carry_count (e:=e.symm) v.1] at z

end

end NR53.Recovery.Extract
