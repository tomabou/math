import NR15.Root.FareTailPrice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable (basis : Basis N Q R g G H ε) (peak : Peak R g W)
variable {s r a d L b ℓ : ℕ} {u v C : ℝ}

include basis peak
theorem core (x : t ≤ 4096*G) (y : n ≤ 4096*N*Q) (w : i ≤ g*j) :
    budget N Q G H ε (exponent Q R g G W) t n i ≤
    100000000000000000000000000 * extraRate N Q H ε * Band.weight Q G W (repeated Q G i j) := by
  have e := basis.setup peak
  have a := e.total (j:=0) (i:=0) x (by simpa using y) (Nat.zero_le ..)
    (fun _ => rfl) (basis.allowed peak)
  have b := tail_add (tail_bound basis peak w) e
  have c := mul_nonneg (show 0 ≤ 50*(N:ℝ)*Q by positivity) e.val
  have f := e.fx
  have p : 0 ≤ extraRate N Q H ε * Band.weight Q G W 0 := by
    unfold extraRate Band.weight;positivity
  have q : 0 ≤ extraRate N Q H ε * (√(Q:ℝ)*repeated Q G i j) := by
    unfold extraRate;positivity
  have t₀ := budget_add (N:=N) (R:=Q) (G:=G) (h:=H) (δ:=ε) (η:=exponent Q R g G W)
    (t:=t) (t':=0) (n:=n) (n':=0) (i:=0) (i':=i)
  simp only [Nat.add_zero,Nat.zero_add] at t₀
  rw [t₀]
  unfold totalPrice at a
  unfold Band.weight at a p ⊢
  push_cast at a p
  linarith only [a,b,c,p,q]

theorem bill (w : i ≤ g*j) :
    score N Q G H m ε (exponent Q R g G W) (g+4) (32*(N*Q)) i ≤
      markup N Q G H m * (100000000000000000000000000 * extraRate N Q H ε *
        Band.weight Q G W (repeated Q G (8*(g+4+i)) (8*(5+j)))) := by
  have l := basis.positive
  have p := basis.posG
  have t := basis.span
  have x := basis.limit
  have y := Nat.mul_le_mul_right Q (show 1 ≤ N by have := basis.fit;omega)
  unfold score tally
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply core basis peak (by omega) _ (by nlinarith)
  rw [mul_assoc 4096]
  omega

end NR15.Root.Fare
