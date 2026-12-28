import GMP.Small.Tape

/-!
# The two directions of a sparse forest solver

On a color class, pin one potential to zero. Given a potential solver
realized by scalar additions, reversing the additions and exchanging
their operands sends demands of zero total to a supported flow.
The conversion does not use a rank algorithm.
-/

namespace GMP.Small

open Finset

abbrev Graph (n e : ℕ) := Fin e → Fin n × Fin n
abbrev Edges := Array (ℕ × ℕ)
abbrev Store := (Array Bool × Array ℕ) × (ℕ × ℕ) × Tape

variable {n e : ℕ} {g : Graph n e}

def EdgesOf (g : Graph n e) (a : Edges) :=
  a.size = e ∧ ∀ i : Fin e, a[i.val]? = some ((g i).1.val,(g i).2.val)

def Bits (z : Fin n → Bit) (a : Array Bit) :=
  a.size = n ∧ ∀ i : Fin n, a[i.val]? = some (z i)

def Connects (g : Graph n e) (S : Finset (Fin e)) (c : Fin n → Fin n) :=
  ∀ t : Fin n → Bit, (∀ i ∈ S, t (g i).1 = t (g i).2) → ∀ v, t v = t (c v)

structure Forest (g : Graph n e) where
  S : Finset (Fin e)
  c : Fin n → Fin n
  constant : ∀ i, c (g i).1 = c (g i).2
  idem : ∀ v, c (c v) = c v
  connected : Connects g S c

def capacity (n e : ℕ) := e+n+n

def outputs (t : Tape) (z : Fin e → Bit) (v : Fin n) :=
  forward t (inject 0 z) (e+n+v.val)

def inputs (t : Tape) (x : Fin n → Bit) (i : Fin e) :=
  reverse t (inject (e+n) x) i.val

def Potential (F : Forest g) (z : Fin e → Bit) (p : Fin n → Bit) : Prop :=
  (∀ i ∈ F.S, p (g i).1 + p (g i).2 = z i) ∧ ∀ v, p (F.c v) = 0

def incidence (g : Graph n e) (v : Fin n) (i : Fin e) : Bit :=
  (if (g i).1 = v then 1 else 0) + (if (g i).2 = v then 1 else 0)

def Balanced (F : Forest g) (x : Fin n → Bit) :=
  ∀ a, ∑ v ∈ univ.filter (fun v => F.c v = a), x v = 0

def Flow (F : Forest g) (x : Fin n → Bit) (y : Fin e → Bit) :=
  (∀ i ∉ F.S, y i = 0) ∧ (Balanced F x → ∀ v, ∑ i, incidence g v i * y i = x v)

structure Realizes (F : Forest g) (t : Tape) : Prop where
  fits : Fits (capacity n e) t
  solve : ∀ z, Potential F z (outputs t z)

structure Rep (F : Forest g) (s : Store) : Prop where
  mask_size : s.1.1.size = e
  mask : ∀ i : Fin e, s.1.1[i.val]? = some (decide (i ∈ F.S))
  colors_size : s.1.2.size = n
  colors : ∀ v : Fin n, s.1.2[v.val]? = some (F.c v).val
  params : s.2.1 = (n,e)
  len : s.2.2.size ≤ (n+e+1)*(2*Time.width n+1)
  valid : Realizes F s.2.2

variable {t : Tape} {F : Forest g}

theorem Realizes.pairing (h : Realizes F t) (z : Fin e → Bit) (x : Fin n → Bit) :
    ∑ v, outputs t z v * x v = ∑ i, z i * inputs t x i := by
  have a := h.fits.transpose (inject 0 z) (inject (e+n) x)
  rw [pair_inject _ _ _ (by rfl),inject_pair _ _ _ (by unfold capacity; omega)] at a
  simpa only [Nat.zero_add,outputs,inputs] using a

private theorem char2_eq {x y : Bit} : x + y = 0 ↔ x = y := by
  constructor
  · intro eq
    calc
      x = x + (y+y) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = y := by rw [←add_assoc,eq,zero_add]
  rintro rfl
  exact CharTwo.add_self_eq_zero _

theorem Potential.gradient {p : Fin n → Bit} {z : Fin e → Bit}
    (h : Potential F z p) (f : Fin n → Bit)
    (eq : ∀ i ∈ F.S, z i = f (g i).1 + f (g i).2) (v : Fin n) :
    p v = f v + f (F.c v) := by
  have a := F.connected (fun u => p u + f u) (by
    intro i hi
    rw [←char2_eq, add_add_add_comm, h.1 i hi,eq i hi,CharTwo.add_self_eq_zero]) v
  rw [h.2,zero_add] at a
  rw [←a,add_left_comm,CharTwo.add_self_eq_zero,add_zero]

theorem Realizes.off (h : Realizes F t) (x : Fin n → Bit) {i : Fin e} (a : i ∉ F.S) :
    inputs t x i = 0 := by
  let z : Fin e → Bit := fun j => if i = j then 1 else 0
  have zero (v : Fin n) : outputs t z v = 0 := by
    simpa using (h.solve z).gradient (fun _ => 0)
      (fun j hj => by simp [z,show i ≠ j by rintro rfl; exact a hj]) v
  have eq := h.pairing z x
  simp only [zero,zero_mul,sum_const_zero] at eq
  simpa [z,ite_mul] using eq.symm

theorem Realizes.flow (h : Realizes F t) (x : Fin n → Bit) :
    Flow F x (inputs t x) := by
  refine ⟨fun _ a => h.off x a, fun bal v => ?_⟩
  let f : Fin n → Bit := fun a => if a = v then 1 else 0
  have val (u : Fin n) := (h.solve (incidence g v)).gradient f
    (fun _ _ => rfl) u
  rw [←h.pairing]
  simp only [val,add_mul,sum_add_distrib,f,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true,←sum_filter]
  rw [bal v,add_zero]

end GMP.Small
