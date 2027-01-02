import NR15.Tier.OADeliver
/-! One executable section of M1. The saturated call is made only
if its pinned route is currently defined. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F}

abbrev Service (F : Type) := Row (Input F) (Local F)
def Engine (γ : Service F) (n : ℕ) (Z₀ : ℝ) :=
  ∀ {J : Type} [DecidableEq J] [Fintype J] {K : Matrix J J F} {h : J → J}
    {e : J → ℕ} {χ : J → Bool} {f : J → F} {ρ : J → ℕ} {x : Input F},
    Fintype.card J ≤ n → Full K h e χ f ρ x →
    ∃ A r, Reply K h e χ f ρ x A r Z₀ ∧ γ x r (localBill χ Z₀)

abbrev Step (F : Type) := (Env F × Label F) × State
def pin (x : Step F) := x.2.2 x.1.2.2.2.1
def beginFirst (x : Step F) := ask x.1.1.1 x.1.2
def endFirst (x : Step F) (r : Local F) : Tx F := (x.1.1,x.2,r,(pin x).2)
def Buy (γ : Service F) : Row (Step F) State :=
  fun x y t => 1 ≤ t ∧ ∃ r t₀, γ (beginFirst x) r t₀ ∧ t₀ ≤ t ∧ Deliver (endFirst x r) y t
def Skip : Row (Step F) State := fun x y t => 1 ≤ t ∧ y = x.2
def First (γ : Service F) : Row (Step F) State :=
  fun x y t => 1 ≤ t ∧ if (pin x).1 then Buy γ x y t else Skip x y t

variable {γ : Service F}

theorem pay_buy (g : Bill F γ) : Bill F (Buy γ) := by
  have gc : Bill F (fun x y t => ∃ c, γ x y c ∧ c ≤ t) := g.weaken 1 (by
    rintro _ _ _ ⟨c,v,k⟩;exact ⟨c,v,by simpa using k⟩)
  apply Bill.uniform
  intro J x y t h
  have q : Budget t := fun i => (h i).1
  choose r c v l d using fun i => (h i).2
  have b : Paid F x r t :=
    ((show Fixed F (beginFirst (F:=F)) by unfold beginFirst; circuit).paid x q).seq
      (gc.paid fun i => ⟨c i,v i,l i⟩)
  let p := fun z : Step F × Local F => endFirst z.1 z.2
  exact ((Paid.input.pair b).thenFixed (show Fixed F p by unfold p; circuit) q).seq
    (pay_deliver.paid d)

theorem pay_first (g : Bill F γ) : Bill F (First γ) := by
  have k : Bill F (Skip (F:=F)) :=
    Bill.fit Prod.snd Fixed.var.snd (fun h => ⟨h.2.symm,h.1⟩)
  apply Bill.by_flag (fun x => (pin x).1) (by circuit) (pay_buy g) k
  rintro x y t ⟨b,u⟩
  exact ⟨b,fun m => by rwa [ite_eq_left m] at u,fun m => by rwa [ite_eq_right m] at u⟩

end NR15.Tier.OA
