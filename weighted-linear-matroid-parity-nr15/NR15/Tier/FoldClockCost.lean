import NR15.Tier.FoldDisplay
/-! Elementary preparation costs: priority sorting, inverse,
and per-column departure labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ}
  (p₀ : ∀ i, Level.Sound (t i) (u i))

def timed (x : Cabinet F) := (book x,priority (Level.directory x))

include p₀

theorem pay_time :
    Paid F (fun i => book (u i)) (fun i => timed (u i)) (fun i => Level.rate (u i)) := by
  refine Paid.input.pair ?_
  apply pay_slots (z:=fun i => book (u i))
    (f:=fun i q => (NR53.enumerate (fun j => earlier (Level.directory (u i))
      (fun _ => 0) j q) (slots u i)).1) p₀ (.num 0)
    (Fixed.var.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have e : Fixed F (fun z : ((Book F × ℕ) × ℕ) =>
      earlier z.1.1.2 (fun _ => 0) z.2 z.1.2) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.snd.fst e
    (fun j : Tick (slots u) => (book (u j.1),j.2.val)) (fun _ => unit_budget _)
    (fun j => unit_slots (p₀ j.1))).fst

theorem pay_queue :
    Paid F (fun i => timed (u i)) (fun i => queue (u i)) (fun i => Level.rate (u i)) := by
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × Mem Ids =>
      arrange (fun _ => 0) z.1.1.2 z.1.2 z.2) := by circuit
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  exact (Fixed.payScan Fixed.var.fst.snd.fst (((Fixed.num 0).pair (Fixed.num 0).empty).empty) e
    (fun i => timed (u i)) b (fun i => rate_slots (p₀ i))).thenFixed
    ((Fixed.var.get (.num 0)).snd) b

omit p₀ in
theorem small_scan (x : Cabinet F) : Level.scanRate x ≤ Level.rate x := by
  refine (Level.work_ge x).trans (le_mul_of_one_le_left
    (zero_le_one.trans ((Level.scan_ge _).trans (Level.work_ge _))) ?_)
  exact_mod_cast (show 1 ≤ Level.capacity x by unfold Level.capacity;omega)

theorem pay_departures :
    Paid F (fun i => book (u i)) (fun i => departures (book (u i)))
      (fun i => Level.rate (u i)) := by
  let w := fun i => Level.width (u i)
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  have c : Budget (fun i => (Level.capacity (u i):ℝ)) := Budget.of_nat
    (fun _ => by unfold Level.capacity;omega)
  refine Paid.tabulate (n:=w) (base:=fun _ => 0)
    (f:=fun i j => number (NR53.enumerate (fun q => inFringe (book (u i)) q j) (slots u i)))
    b c 1 ?_ ((Level.fixed_width Fixed.var.fst).paid _ b) ((Fixed.num 0).paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul,mul_comm,Level.rate]
    exact mul_le_mul_of_nonneg_left ((Level.width_le _).trans (Level.work_ge _)) (by positivity)
  have e : Fixed F (fun z : (Book F × ℕ) × ℕ => inFringe z.1.1 z.2 z.1.2) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.snd.fst e
    (fun j : Tick w => (book (u j.1),j.2.val)) (c.pull (fun j : Tick w => j.1))
    (fun j => Nat.cast_le.mpr (cap (p₀ j.1)))).thenFixed
      (show Fixed F number by unfold number; circuit) (c.pull (fun j : Tick w => j.1))

end Wave
end NR15.Tier.Fold
