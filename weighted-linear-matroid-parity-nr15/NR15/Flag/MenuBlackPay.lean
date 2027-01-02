import NR15.Flag.MenuBlack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {q : ι → Black} (h₀ : Budget T) (p₀ : ∀ i, ((q i).1.1.1:ℝ) ≤ T i)
include p₀ h₀

theorem paid_topics (c f : Bool) :
    Paid F q (fun i => topics (q i,remaining c f (q i))) T := by
  have p : Fixed F (fun u : Black × ℕ => keep c f u.1 u.2) := by
    cases c <;> cases f <;> simp [keep] <;> circuit
  have y := (Fixed.var (X:=Black) (F:=F))
  have r := Stack.paid_take q y.fst.fst p h₀ p₀
  let a (i : ι) := (q i,remaining c f (q i))
  have u := (Fixed.var (X:=Black × Ids) (F:=F)).snd.fst
  have z : Paid F a (topics ∘ a) T :=
    (u.paid a h₀).pair
      (u.payTab (Fixed.num 0) (f:=fun j : (Black × Ids) × ℕ =>
        (Deck.row j.1.1.1 (j.1.2.2 j.2)).1.1) (by circuit) a h₀
        (fun i => (Nat.cast_le.mpr (Stack.take_len _ _ _)).trans (p₀ i)))
  exact ((y.paid q h₀).pair r).seq z

theorem paid_black : Paid F q (black F ∘ q) T := by
  have r (f : Bool) := (paid_topics h₀ p₀ false f (F:=F)).pair
    (paid_topics h₀ p₀ true f (F:=F))
  have p : Fixed F (fun j : Black × ℕ => dest j.1 j.2) := by circuit
  have u : Fixed F (fun j : Black × ℕ => Lace.relayAt F (j.1.2.2 (dest j.1 j.2))) := by circuit
  exact (((Fixed.bit false).paid q h₀).pair ((r true).pair (r false))).pair
    (pay_scatter Fixed.var.fst.fst.fst p u (b:=fun _ _ => zero F)
      (by apply Fixed.empty;circuit) h₀ p₀)

end NR15.Flag.Aux.Station.Menu

