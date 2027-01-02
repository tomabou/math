import NR15.Flag.MacroBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} 
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}

open NR53.Phys.Uncut
variable {ι : Type*} {δ : ℝ} {g₀ : ℕ}
variable {n₀ d₀ N₀ H₀ M₀ lo₀ C₀ g₁ : ι → ℕ} {z₀ : ι → Shelf F} {V₀ U₀ : ι → Grid F}
    {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {u₀ : ι → Addr} {h₀ : ι → Mem F} {a₀ : ι → Mem ℕ} {y₀ : ι → Cabinet F}
    {ν₀ : ∀ i, Fin (n₀ i) → Prop} {marks₀ : ι → Mem Bool}

section
variable (e : 0 < δ)
    (v : ∀ i, Static (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (lo₀ i) (C₀ i) (g₁ i)
      (ν₀ i) (marks₀ i) (z₀ i) (V₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i))
include v e

set_option maxHeartbeats 1600000 in
theorem paid_finish
    (U₀ : ι → Grid F) :
    Paid F (fun i => (input (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (lo₀ i) (marks₀ i)
        (z₀ i) (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),
        Uncut.thin (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start))
      (fun i => stationary (n₀ i) (d₀ i) (N₀ i) (H₀ i) (lo₀ i) (marks₀ i)
        (z₀ i) (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i))
      (fun i => charge δ (N₀ i) (H₀ i) (M₀ i) (C₀ i)) := by
  let _ : ∀ i, NeZero (n₀ i) := fun i => (v i).pos
  let y := fun i => (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start
  let X := fun i => (input (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (lo₀ i) (marks₀ i)
      (z₀ i) (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),Uncut.thin (y i))
  let B := fun i => charge δ (N₀ i) (H₀ i) (M₀ i) (C₀ i)
  have c := fun i => (v i).funds e
  have b : Budget B := fun i => (v i).one e
  have p := Paid.input (F:=F) (a:=X) (T:=B)
  have j := (p.snd.pair p.fst.fst.fst.snd).seq
    ((Refit.paid_scatter e (fun i => (v i).scatter)).mono (fun i => (c i).1))
  have n : Fixed F (fun x : Case F => x.1.1.1.1) := by circuit
  have lit := p.fst.seq (n.payTab (.bit false) (show Fixed F
    (fun x : Case F × ℕ => decide (x.2 < x.1.1.1.1.2)) by circuit) (fun i => (X i).1)
    b (fun i => (v i).linear e))
  have m := p.fst.thenFixed (show Fixed F (fun x : Case F =>
    (x.1.1.1.1,x.2.1,x.1.1.2.1,x.2.2.1,x.1.1.2.2)) by circuit) b
  have old := p.fst.thenFixed (show Fixed F (fun x : Case F =>
    let w := x.1.2.1.1.pack
    (w.tape,w.2)) by circuit) b
  have marks := p.fst.snd.snd.snd
  have u := (((m.pair (lit.pair old)).pair p.fst.fst.snd.snd.fst).pair
    (marks.pair (p.fst.thenFixed (show Fixed F (fun _ : Case F => true) by circuit) b))).seq
      ((Tidy.paid_sweep e (fun i => (v i).pre) U₀ (fun _ => true)).mono (fun i => (c i).2.1))
  have w := (((m.pair (lit.pair j.fst.fst)).pair u).pair
    (marks.pair (p.fst.thenFixed (show Fixed F (fun _ : Case F => false) by circuit) b))).seq
      ((Tidy.paid_sweep e (fun i => (v i).post)
          (fun i => Tidy.sweep (n₀ i) (N₀ i) (H₀ i) (lo₀ i) (z₀ i).old (D₀ i) (p₁ i)
            (Retie.lit (n₀ i) (d₀ i)) (marks₀ i) true (U₀ i)) (fun _ => false)).mono (fun i => (c i).2.1))
  have data := p.fst.thenFixed (show Fixed F (fun x : Case F =>
    (x.1.2.1.1.pack.tags,x.1.2.2.2)) by circuit) b
  have r := ((p.fst.fst.fst.fst.fst.pair (lit.pair w)).pair j.snd).pair j.fst.fst.fst
  exact ((r.pair data).pair j.fst.fst.snd).pair j.fst.snd

end
end NR15.Flag.Macro
