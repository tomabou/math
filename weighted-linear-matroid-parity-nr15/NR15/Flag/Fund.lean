import NR53.Prefix
import Mathlib.Data.Nat.Sqrt

/-!
A harmonic potential for T0. The cap is the square of (h/t+1), with
integer division. The successful trial pays out of area if it reaches
the cap, and out of the potential if a vertex or singleton disappears.
The final unrestricted trials use the same potential. No lower bound
on the last dyadic band, nor a separate Cauchy--Schwarz bound, is needed.
-/
set_option autoImplicit false
namespace NR15.Flag.Tail
open Finset NR53 NR53.Snapshot

variable {h m j t δ q b g : ℕ}

def side (h t : ℕ) := h/t + 1
def cap (h t : ℕ) := side h t * side h t
def depth (δ : ℕ) := Nat.sqrt δ + 1

theorem side_span (ht : 0 < t) : h ≤ t * side h t := by
  rw [side,mul_add,mul_one]
  have := Nat.mod_add_div h t
  have := Nat.mod_lt h ht
  omega

theorem side_small (ht : h < t) : side h t = 1 := by
  rw [side,Nat.div_eq_of_lt ht]

theorem full (ht : 0 < t) (w : cap h t ≤ δ) : h * side h t ≤ t*δ :=
  (Nat.mul_le_mul_right _ (side_span ht)).trans
    ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ w))

theorem unlimited (ht : 0 < t) : h * depth δ ≤ t*δ + h*side h t := by
  by_cases a : Nat.sqrt δ ≤ h/t
  · exact (Nat.mul_le_mul_left h (Nat.succ_le_succ a)).trans
      (Nat.le_add_left _ _)
  have e : h ≤ t * Nat.sqrt δ :=
    (side_span ht).trans (Nat.mul_le_mul_left _ (show side h t ≤ Nat.sqrt δ by
      unfold side; omega))
  rw [depth,mul_add,mul_one]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_right _ e).trans
      ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _)))
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

def tickets (h m : ℕ) := ∑ i ∈ range m, (3*h)/(i+1)

/-- m is the number of live singletons plus the number of vertices.
The extra q tickets on the last 3b transitions pay for unbuffered work,
including the case where no consumption is found. -/
def fund (h q b m : ℕ) := m + tickets h m + q * min m (3*b)

theorem fund_mono (a : j ≤ m) : fund h q b j ≤ fund h q b m :=
  Nat.add_le_add (Nat.add_le_add a (sum_le_sum_of_subset (range_mono a)))
    (Nat.mul_le_mul_left _ (min_le_min a le_rfl))

theorem ticket_step (a : j < m) (s : m ≤ 3*t) :
    tickets h j + h/t ≤ tickets h m := by
  have hm : 0 < m := by omega
  have v : h/t ≤ (3*h)/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    exact (Nat.mul_le_mul_left _ s).trans
      ((show h/t*(3*t) = 3*(t*(h/t)) by ring).le.trans
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold tickets
  rw [sum_range_succ]
  exact Nat.add_le_add (sum_le_sum_of_subset (range_mono (Nat.le_of_lt_succ a))) v

theorem fund_step (a : j < m) (s : m ≤ 3*t) :
    fund h q b j + side h t ≤ fund h q b m := by
  have e := ticket_step (h:=h) a s
  have t := Nat.mul_le_mul_left q (min_le_min a.le (le_refl (3*b)))
  unfold fund side
  omega

theorem fund_end (a : j < m) (s : m ≤ 3*t) (z : t ≤ b) :
    fund h q b j + side h t + q ≤ fund h q b m := by
  have e := ticket_step (h:=h) a s
  have t := Nat.mul_le_mul_left q (show min j (3*b) + 1 ≤ min m (3*b) by omega)
  rw [Nat.mul_succ] at t
  unfold fund side
  omega

/-- Three kinds of actual progress. For a cut or consumption, the
before/after pending counts suffice. For the last group we use the
*actual* width, with zero allowed. -/
inductive Progress (h q b t m j δ : ℕ) : ℕ → Prop where
  | capped (same : j ≤ m) (wide : cap h t ≤ δ) : Progress h q b t m j δ (side h t)
  | contracted (less : j < m) : Progress h q b t m j δ (side h t)
  | final (less : j < m) (few : t ≤ b) : Progress h q b t m j δ (depth δ + q)

theorem Progress.positive (v : Progress h q b t m j δ g) : 0 < g := by
  cases v with
  | capped => exact Nat.succ_pos _
  | contracted => exact Nat.succ_pos _
  | final => exact Nat.add_pos_left (Nat.succ_pos _) _

theorem Progress.pay (ht : 0 < t) (s : m ≤ 3*t)
    (v : Progress h q b t m j δ g) :
    h*(fund h q b j + g) ≤ h*fund h q b m + t*δ := by
  cases v with
  | capped same wide =>
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (fund_mono same)) (full ht wide)
  | contracted less =>
    exact (Nat.mul_le_mul_left _ (fund_step less s)).trans (Nat.le_add_right _ _)
  | final less few =>
    have a := Nat.mul_le_mul_left h (fund_end (q:=q) (h:=h) less s few)
    rw [mul_add,mul_add] at a
    have c := unlimited (δ:=δ) (h:=h) ht
    rw [mul_add,mul_add]
    omega

variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {c : Fin p → ℤ} {U V W : Snapshot r p e} {B C : Counts}
  {l : ℕ}

def pending (U : Snapshot r p e) := U.vertices + U.live.card

theorem chain (u : Prefix A c U V B) (v : Prefix A c V W C) :
    Prefix A c U W (B.append C) := by
  induction v with
  | start =>
    have eq : B.append Counts.zero = B := rfl
    rwa [eq]
  | @more Y Z D E pre step ih =>
    have eq : B.append (D.append E) = (B.append D).append E := by
      simp [Counts.append,add_assoc]
    rw [eq]
    exact .more ih step

/-- This certificate concerns only numerical movement and pending counts.
In particular it contains no runtime hypothesis. -/
structure Debit (A : Mat F r p) (c : Fin p → ℤ) (h q b : ℕ)
    (U V : Snapshot r p e) (B : Counts) (g : ℕ) : Prop where
  trace : Prefix A c U V B
  paid : h*(fund h q b (pending V) + g) ≤ h*fund h q b (pending U) + B.area

theorem Debit.empty (u : U.valid A c) : Debit A c h q b U U Counts.zero 0 :=
  ⟨.start u,le_rfl⟩

theorem Debit.silent (u : Prefix A c U V B) (v : pending V ≤ pending U) :
    Debit A c h q b U V B 0 :=
  ⟨u,(Nat.mul_le_mul_left _ (fund_mono v)).trans (Nat.le_add_right _ _)⟩

theorem Debit.step (u : Prefix A c U V B) (ht : 0 < U.live.card)
    (s : pending U ≤ 3*U.live.card)
    (area : U.live.card * δ ≤ B.area)
    (v : Progress h q b U.live.card (pending U) (pending V) δ g) :
    Debit A c h q b U V B g :=
  ⟨u,(v.pay ht s).trans (Nat.add_le_add_left area _)⟩

theorem Debit.join (u : Debit A c h q b U V B g) (v : Debit A c h q b V W C l) :
    Debit A c h q b U W (B.append C) (g+l) := by
  refine ⟨chain u.trace v.trace,?_⟩
  have a := u.paid
  have d := v.paid
  rw [mul_add] at a d
  rw [mul_add,mul_add h g]
  simp only [Counts.append]
  omega

/-- Allow every tail entry point, including a nonempty observation
record and prior work in the same digit. -/
theorem Debit.width_bound (v : Debit A c h q b V W C g)
    (u : Prefix A c U V B) (hh : 0 < h) (hr : r ≤ h*h)
    {K : Selection p} (full : Completed A K ∅)
    (start : 4*cost c K ≤ U.amount c + 12*r)
    (empty : U.marks = ∅) (small : U.vertices ≤ 2*r) :
    g ≤ fund h q b (pending V) + 15000*h*logFactor r := by
  have t := ((chain u v.trace).w6 full start empty small).1
  simp only [Counts.append] at t
  have m : C.area ≤ 15000*r*logFactor r := by omega
  have d := v.paid
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [mul_add]
  have z : 15000*r*logFactor r ≤ h*(15000*h*logFactor r) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15000 hr)).trans (by apply le_of_eq; ring)
  rw [mul_add] at d
  omega

end NR15.Flag.Tail
