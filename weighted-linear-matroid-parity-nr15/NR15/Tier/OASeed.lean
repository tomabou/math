import NR15.Tier.OASecondServe
import NR15.Root.Process
import NR15.Root.PeelOff
/-! The initial continuation table and the single global black list. -/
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

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

def seed (a : Input F) : State :=
  ((0,fun _ => Stack.zero), Stack.spread (source a.1.1) (fun _ => (false,Stack.zero))
    (fun j => (if a.1.2 j = 0 then false else true,Stack.zero)))

theorem seed_ok (p : Valid K h e χ f ρ a) (m : ∀ i ∈ T, f i = 0) :
    Sealed K h e f ρ T (seed a) := by
  obtain ⟨ι,u⟩ := initialOrder h
  refine ⟨[],start f,⟨ι,empty p.stars m u⟩,⟨rfl,by simp⟩,?_⟩
  intro i
  have b : e i ∈ support (source a.1.1) := by
    rw [p.actual.all.1]
    exact mem_image_of_mem _ (mem_univ i)
  by_cases y : f i = 0
  · simp [seed,Stack.spread_on b,start,p.source,y,Points]
  simp [seed,Stack.spread_on b,start,p.source,y,Points,Stack.Lists,Stack.zero,
    support,arms,Wires.touched]

theorem pay_seed {J : Type} {a : J → Input F} {t : J → ℝ}
    (u : Budget t) (b : ∀ i, ((source (a i).1.1).1:ℝ) ≤ t i) :
    Paid F a (fun i => seed (a i)) t := by
  let f := fun z : Input F × ℕ => (if z.1.1.2 z.2 = 0 then false else true,Stack.zero)
  let g := fun _ : Input F => fun _ : ℕ => (false,Stack.zero)
  have p := Stack.pay_spread (show Fixed F f by unfold f; circuit)
    (show Fixed F (fun z : Input F => source z.1.1) by circuit)
    (show Fixed F g by unfold g; circuit) u b
  exact ((show Fixed F (fun _ : Input F => ((0,fun _ => Stack.zero) : Output)) by
    circuit).paid a u).pair p

theorem pay_env {J : Type} {a : J → Input F} {t : J → ℝ}
    (u : Budget t) (b : ∀ i, ((source (a i).1.1).1:ℝ) ≤ t i) :
    Paid F a (fun i => env (a i)) t := by
  have p := (Fixed.var.fst.fst.paid a u).seq (pay_packet (F:=F) u b)
  exact Paid.input.pair (p.thenFixed
    (show Fixed F (fun x : Packet => Many.side x.1 true) by circuit) u)

end NR15.Tier.OA
