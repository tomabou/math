import FastLDMI.MM.Fast

/-!
Exactly which data come from the integral rank theorem? This module
describes the constants by finite vectors of integers. Their conversion
into field elements is part of each run, including all array construction.
All formulas for work below are conclusions about the interpreter.
-/
namespace FastLDMI.Audit.Coefficients
open MM
variable {A F : Type} {a b c m n k r : ℕ}

abbrev Table (r m n : ℕ) := Vector (Vector (Vector ℤ n) m) r

def store (w : Tensor ℤ r m n) : Table r m n :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (w i j)

def view (w : Table r m n) : Tensor ℤ r m n :=
  fun i j k => ((w.get i).get j).get k

theorem view_store (w : Tensor ℤ r m n) : view (store w) = w := by
  funext i j k; simp only [view,store,vec_get]

structure Fixed where
  base : ℕ
  valid : 2 ≤ base
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  x : Table r a c
  y : Table r c b
  z : Table r a b

def fixed (s : Seed) : Fixed :=
  ⟨s.base,s.base_ge,s.a,s.b,s.c,s.rank,store s.tables.1,store s.tables.2.1,store s.tables.2.2⟩

def Fixed.seed (d : Fixed) : Seed :=
  ⟨d.base,d.valid,d.a,d.b,d.c,d.r,view d.x,view d.y,view d.z⟩

theorem seed_fixed (s : Seed) : (fixed s).seed = s := by
  simp only [fixed,Fixed.seed,view_store]

theorem visit_sum (u : Fin n → ℕ) (l : List (Fin n)) :
    visits u l = 1 + 3*l.length + (l.map u).sum := by
  induction l with
  | nil => simp [visits]
  | cons i t ih =>
    simp only [visits,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem fixed_sum (u : Fin n → ℕ) :
    Counts.fixed u = 4 + 3*n + ∑ i, u i := by
  rw [Counts.fixed,visit_sum,List.length_finRange,
    ← List.sum_toFinset u (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ from by ext; simp]
  change 1+(2+(1+3*n+Finset.univ.sum u)) = 4+3*n+Finset.univ.sum u
  omega

/-- In the negative case the extra five actions include loading zero
and subtracting the constructed magnitude. -/
theorem literal_cost (z : ℤ) :
    Counts.literal z = 1 + 5*z.natAbs + if z < 0 then 5 else 0 := by
  cases z <;> simp [Counts.literal]
  omega

def cost (w : Tensor ℤ r m n) :=
  4 + 3*r + ∑ i, (4 + 3*m + ∑ j, (4 + 3*n +
    ∑ k, (1 + 5*(w i j k).natAbs + if w i j k < 0 then 5 else 0)))

theorem tensor_cost (w : Tensor ℤ r m n) : Counts.tensor w = cost w := by
  simp only [Counts.tensor,fixed_sum,literal_cost,cost]

def fee (w : Tables ℤ a b c r) := cost w.1 + (cost w.2.1 + cost w.2.2 + 2) + 2

theorem startup (w : Tables ℤ a b c r) : Counts.startup w = fee w := by
  simp only [Counts.startup,fee,tensor_cost]

theorem conversion [CommRing F] (w : Tables ℤ a b c r) (x : A) :
    (Program.load (F:=F) w).run x = ⟨liftTables F w,fee w⟩ := by
  rw [Program.run_eq,Program.load_val,Program.load_work,startup]

open OAI.LinearAlgebra.MatrixExponent

/-- One integer table for all fields and every input size. Only the
proof introduces the real exponents. -/
theorem fixed_formula {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (gap : Rectangle.U x y z < t) :
    ∃ d : Fixed, Format d.seed x y z t ∧
      ∀ (F : Type) [CommRing F] (A : Type) (v : A),
        let u := (Program.load (F:=F) d.seed.tables).run v
        Identity u.value ∧ u.cost = fee d.seed.tables := by
  obtain ⟨s,e⟩ := format_exists hx hy hz gap
  refine ⟨fixed s,?_⟩
  rw [seed_fixed]
  refine ⟨e,?_⟩
  intro F inst A v
  rw [conversion]
  exact ⟨Identity.lift (F:=F) e.identity,rfl⟩

end FastLDMI.Audit.Coefficients
