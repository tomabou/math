import NR15.Tier.FoldIndexCost
/-! Uniform physical cost of all lists, relative ordering, child
pointers, heavy pointers and white exit depths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {X Y : Type} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

abbrev Arg (F : Type) := (Book F × Mem ℕ) × ℕ

def markedBook (x : Cabinet F) := (book x,spine (book x))
def arg (x : Cabinet F) (q : Slot x) : Arg F := (markedBook x,q.val)

variable (q₀ : ∀ i, Slot (u i))

include p₀ in
theorem pay_leave :
    Paid F (fun i => arg (u i) (q₀ i)) (fun i => leaveAt (book (u i)) (q₀ i).val)
      (fun i => unit (u i)) := by
  let z := fun i => arg (u i) (q₀ i)
  let m := fun i => Level.width (u i)
  let r := fun i => headAt (Level.directory (u i)) (q₀ i).val
  let c := fun i => Uncut.thin (u i)
  let a := fun i => (logFactor (Level.depth (u i) (r i) + 1):ℝ)
  have b : Budget (fun i => unit (u i)) := fun _ => unit_budget _
  have d : Budget a := fun _ => by unfold a; exact_mod_cast logFactor_pos _
  apply Paid.tabulate (n:=m) (base:=fun _ => 0)
    (f:=fun i => Level.boundary (c i) (r i)) b d 1
  · intro i
    have l : r i < Level.width (u i) := (hub_lt (p₀ i) (q₀ i)).trans_eq (p₀ i).dim.symm
    rw [Nat.cast_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (Level.width_le _) (d.nonneg i)).trans
      ((Level.allowance l).trans (unit_work _))
  · exact (Level.fixed_width (F:=F) Fixed.var.fst.fst.fst).paid z b
  · exact (Fixed.num 0).paid _ b
  · have h : Fixed F (fun y : Arg F × ℕ =>
        (y.1.1.1.1,headAt y.1.1.1.2 y.1.2,y.2)) := by circuit
    exact (h.paid (fun j : Tick m => (z j.1,j.2.val)) (d.pull Sigma.fst)).seq
      (Level.paid_boundary (I:=Tick m) (fun j => c j.1) (fun j => r j.1) (fun j => j.2.val))

theorem pay_filter (f : Arg F × ℕ → Bool) (e : Fixed F f) :
    Paid F (fun i => arg (u i) (q₀ i))
      (fun i => NR53.enumerate (fun j => f (arg (u i) (q₀ i),j)) (Level.width (u i)))
      (fun i => unit (u i)) :=
  Fixed.enumerate (Level.fixed_width Fixed.var.fst.fst.fst) e _
    (fun _ => unit_budget _) (fun i => unit_width (u i))

theorem pay_collect (f : Arg F × ℕ → Bool) (e : Fixed F f) :
    Paid F (fun i => arg (u i) (q₀ i))
      (fun i => collect (book (u i)) (q₀ i).val (fun j => f (arg (u i) (q₀ i),j))
        (Level.width (u i))) (fun i => unit (u i)) := by
  have c : Fixed F (fun y : (Arg F × ℕ) × Mem Ids =>
      if f y.1 then store y.2 (below y.1.1.1.1 y.1.1.2 y.1.2)
        (pushId y.1.2 (y.2 (below y.1.1.1.1 y.1.1.2 y.1.2))) else y.2) := by circuit
  exact Fixed.payScan (Level.fixed_width Fixed.var.fst.fst.fst)
    (((Fixed.num 0).pair (Fixed.num 0).empty).empty) c
    (fun i => arg (u i) (q₀ i)) (fun _ => unit_budget _) (fun i => unit_width (u i))

include p₀ in
theorem pay_packet :
    Paid F (fun i => arg (u i) (q₀ i))
      (fun i => packet (book (u i)) (spine (book (u i))) (q₀ i).val)
      (fun i => unit (u i)) := by
  have e₁ := pay_filter q₀ (fun z => inHead z.1.1.1 z.1.2 z.2) (by circuit)
  have e₂ := pay_filter q₀ (fun z => inFoot z.1.1.1 z.1.2 z.2) (by circuit)
  have e₃ := pay_filter q₀ (fun z => inLight z.1.1.1 z.1.1.2 z.1.2 z.2) (by circuit)
  have e₄ := pay_filter q₀ (fun z => inRow z.1.1.1 (inHead z.1.1.1 z.1.2) z.2) (by circuit)
  have e₅ := pay_filter q₀ (fun z => inRow z.1.1.1 (inLight z.1.1.1 z.1.1.2 z.1.2) z.2) (by circuit)
  have e₆ := pay_filter q₀ (fun z => inFringe z.1.1.1 z.1.2 z.2) (by circuit)
  have e₇ := pay_filter q₀ (fun z => childHub z.1.1.1 z.1.2 z.2) (by circuit)
  have a := pay_collect q₀ (fun z => under z.1.1.1 z.1.2 z.2) (by circuit)
  have b := pay_collect q₀ (fun z => underRows z.1.1.1 z.1.2 z.2) (by circuit)
  exact (e₁.pair (e₂.pair e₃)).pair ((e₄.pair (e₅.pair e₆)).pair
    (e₇.pair ((a.pair b).pair (pay_leave p₀ q₀))))

include p₀

theorem pay_extras :
    Paid F (fun i => book (u i)) (fun i => extras (book (u i))) (fun i => Level.rate (u i)) := by
  apply (Paid.input.pair ((Paid.input.pair (pay_levels p₀)).seq (pay_spine p₀))).seq
  apply pay_slots (z:=fun i => markedBook (u i)) (base:=blank)
    (f:=fun i => packet (book (u i)) (spine (book (u i)))) p₀ (by circuit)
    (Fixed.var.fst.snd.fst.paid _ (fun _ => Level.rate_ge _))
  exact pay_packet (u:=fun j : Tick (slots u) => u j.1) (t:=fun j => t j.1)
    (fun j => p₀ j.1) (fun j => j.2)

def output (x : Cabinet F) := (index (book x),extras (book x))

theorem pay_output :
    Paid F (fun i => Uncut.thin (u i)) (fun i => output (u i)) (fun i => Level.rate (u i)) :=
  (pay_book p₀).seq ((pay_index p₀).pair (pay_extras p₀))

end NR15.Tier.Fold
