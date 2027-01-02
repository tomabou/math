import NR15.Root.Published

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {ι : Type*} {E : Type} {A : ι → E} {B : ι → Pack F} {T : ι → ℝ} {mask : ι → Mem Bool}
variable (c₀ : Paid F A B T) (t₀ : Budget T)
    (t₁ : ∀ i, ((high (B i)-low (B i) : ℕ) : ℝ) ≤ T i)
    (t₂ : ∀ i, (size (B i) : ℝ) ≤ T i)
include c₀ t₀ t₁

theorem paid_spool (u : Bool) : Paid F A (fun i => spoolOf (B i) u) T := by
  let f := fun w : (Pack F × ℕ) × Program F =>
    let e := w.1.1
    let j := w.1.2
    bundle w.2 u (base e+j) (low e+j) (nodes e (low e+j))
  exact c₀.seq (DNS.payScan (n:=fun e => high e-low e) (s:=fun e => (input e,empty F))
    (by circuit) (by circuit) (show Fixed F f by unfold f; circuit) t₀ t₁)

theorem paid_names : Paid F A (fun i => names (B i)) T :=
  (paid_spool c₀ t₀ t₁ false).fst

include t₂

theorem paid_posted : Paid F A (fun i => posted (B i) (size (B i))) T := by
  let f := fun w : ((Pack F × Cable) × ℕ) × Records =>
    let e := w.1.1.1
    let i := w.1.2
    record w.2 i (lamp w.1.1.2 (top e+i) (sheet e i).1)
  exact (c₀.pair (paid_names c₀ t₀ t₁)).seq <|
    DNS.payScan (n:=fun r => size r.1) (s:=fun _ => blank)
      (by circuit) (by circuit) (show Fixed F f by unfold f; circuit) t₀ t₂

theorem paid_code (u : Bool) (t₃ : Paid F A mask T) :
    Paid F A (fun i => code (B i) u (mask i)) T := by
  let f := fun w : ((Pack F × Cable × Wires.Code F × Mem Bool) × ℕ) × Wires.Code F =>
    let e := w.1.1.1
    let i := w.1.2
    runGate w.1.1.2.1 u (top e) w.1.1.2.2.2 i (sheet e i).1 w.2
  have p := c₀.pair ((paid_names c₀ t₀ t₁).pair ((paid_spool c₀ t₀ t₁ u).snd.pair t₃))
  exact p.seq <| DNS.payScan (n:=fun r => size r.1) (s:=fun r => r.2.2.1)
    (by circuit) (by circuit) (show Fixed F f by unfold f; circuit) t₀ t₂

theorem paid_publish : Paid F A (fun i => publish (B i)) T := by
  have d : Paid F A (fun _ => all) T :=
    (show Fixed F (fun _ : E => all) by circuit).paid _ t₀
  have z := paid_code c₀ t₀ t₁ t₂ false d
  have w := paid_code c₀ t₀ t₁ t₂ true d
  have p := paid_posted c₀ t₀ t₁ t₂
  have g := c₀.thenFixed (f:=size) (by circuit) t₀
  have h := c₀.thenFixed (f:=endAt) (by circuit) t₀
  exact ((z.pair p.fst.fst).pair w).pair
    ((g.pair p.fst.snd).pair (p.snd.fst.pair h))

end NR15.Root.Loom
