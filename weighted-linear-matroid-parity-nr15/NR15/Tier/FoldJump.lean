import NR15.Tier.FoldRows
/-! Collapse all simultaneous openings with a fixed pivot. The
entry just before a white exit is a difference of prefix fields. -/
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

def credit (x : Cabinet F) (i d : ℕ) :=
  Pile.factor (Slice.pileAt x d i)
def flow (x : Cabinet F) (i d e : ℕ) := credit x i d - credit x i e

def Sums (n : ℕ) (x : Cabinet F) :=
  ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)

theorem thin_credit (x : Cabinet F) (i d : ℕ) :
    credit (Uncut.thin x) i d = credit x i d := by
  rw [credit,thin_pileAt,Pile.factor,thin_prefix]
  rfl

theorem thin_flow (x : Cabinet F) : flow (Uncut.thin x) = flow x := by
  funext i d e
  simp only [flow,thin_credit]

theorem fixed_flow {X : Type} {w : X → Cabinet F} {i d e : X → ℕ}
    (h : Fixed F w) (a : Fixed F i) (b : Fixed F d) (c : Fixed F e) :
    Fixed F fun x => flow (w x) (i x) (d x) (e x) :=
  (Pile.fixed_factor (Pile.fixed_slice (h.snd.get a) b)).sub
    (Pile.fixed_factor (Pile.fixed_slice (h.snd.get a) c))

theorem credit_step (g : Sums n x) (u : d < Level.depth x i.val) :
    credit x i.val d = credit x i.val (d+1) + Slice.scalar x d i.val := by
  have v : 0 < (Pile.sliceAt (x.2 i.val) d).2.1 := by
    rw [Pile.slice_height]
    exact Nat.sub_pos_of_lt u
  have w : Slice.pileAt x (d+1) i.val = Pile.pop (Slice.pileAt x d i.val) := by
    simp only [Slice.pileAt,Pile.slice_agrees,Function.iterate_succ_apply']
  rw [credit,credit,w]
  exact ((g i).slice d).factor_pop v

theorem flow_step (g : Sums n x) (u : d < Level.depth x i.val) (m : ℕ) :
    flow x i.val m (d+1) = flow x i.val m d + Slice.scalar x d i.val := by
  unfold flow
  rw [credit_step g u]
  ring

theorem head_at (p : Level.Sound n x) (m : i ∈ Level.cell x d a) :
    Level.head x i d = a :=
  Fin.ext ((Level.head_eq p m.1).trans m.2)

theorem pivot_fixed (p : Level.Sound n x) (h : Physical x C) (q : Slot x)
    (u : top q ≤ d) (b : d ≤ bot q) (i : Fin n) :
    trace x C d (hub p q) i = trace x C (top q) (hub p q) i := by
  induction d, u using Nat.le_induction with
  | base => rfl
  | succ d a ih =>
    have f := persists (bottom p q) a (Nat.le_of_succ_le b)
    have k := persists (bottom p q) (Nat.le.step a) b
    rw [forward,head_at p f,h.pinned _ _ k.1 f.2,diagonal h.diag,zero_mul,mul_zero,
      add_zero,sub_zero]
    exact ih (Nat.le_of_succ_le b)

theorem advance (p : Level.Sound n x) (h : Physical x C) (g : Sums n x) (q : Slot x)
    (u : top q ≤ d) (b : d ≤ bot q)
    (m : i ∈ Level.cell x d (hub p q)) (w : j ∈ Level.cell x d (hub p q)) :
    trace x C d i j = trace x C (top q) i j +
      flow x i.val (top q) d * trace x C (top q) (hub p q) j -
      flow x j.val (top q) d * trace x C (top q) (hub p q) i := by
  induction d, u using Nat.le_induction with
  | base => simp [flow]
  | succ d a ih =>
    have l := Nat.le_of_succ_le b
    have v := within p (persists (bottom p q) a l)
      (persists (bottom p q) (Nat.le.step a) b) (Nat.le_succ d)
    rw [forward,head_at p (v m),ih l (v m) (v w),pivot_fixed p h q a l,pivot_fixed p h q a l,
      flow_step g m.1,flow_step g w.1]
    ring

theorem after (p : Level.Sound n x) (h : Physical x C) (g : Sums n x) (q : Slot x)
    (u : top q ≤ d) (b : d ≤ bot q)
    (m : i ∈ Level.cell x d (hub p q)) (w : j ∈ Level.cell x d (hub p q))
    (l : d < Level.depth x i.val) (f : d < Level.depth x j.val) :
    trace x C (d+1) i j = trace x C (top q) i j +
      flow x i.val (top q) (d+1) * trace x C (top q) (hub p q) j -
      flow x j.val (top q) (d+1) * trace x C (top q) (hub p q) i := by
  rw [forward,head_at p m,advance p h g q u b m w,pivot_fixed p h q u b,pivot_fixed p h q u b,
    flow_step g l,flow_step g f]
  ring

end Wave
end NR15.Tier.Fold
