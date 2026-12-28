import GMP.Queries.Bounds.Open

/-! # Uniformity of the logarithmic factors -/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Structures GMP.Shell.Meta Levels Classes Posts
open Keys (Bit)

variable {n m ℓ p w b c d A : ℕ} {v : Kind} {R Y V : Type}
  {f : System R Y} {P : Log V R Y}

section
variable {x y r z : ℕ → ℕ}

theorem comp (a : Poly x) (b : Poly y) : Poly (fun w => x (y w)) := by
  obtain ⟨d,c⟩ := a
  exact ((b.add (.const 2)).pow d).smaller fun w => c (y w)

theorem bits_poly : Poly bits := (Poly.const 32).mul .arg

theorem space_poly (h : Poly x) : Poly (fun w => spaceRate (x w)) := by
  have pool : Poly (fun w => poolRate exponent (x w)) :=
    ((Poly.const 46).mul ((Poly.const 2).mul h)).mul
      (.const (Levels.factor (digits exponent)^8192))
  exact pool.add (((Poly.const 12).mul
    (((Poly.const 2).mul ((Poly.const 2).mul h)).add (.const 1))).mul (.const ((arity+2)^4)))

theorem rate_poly (a : Poly x) (b : Poly y) (c : Poly r) :
    Poly (fun w => rate (x w) (y w) (r w)) := by
  have t := (Poly.const 2).mul a
  have s := (Poly.const 4).mul a
  have u := (Poly.const 2).add ((Poly.const 3).add
    (t.mul (((Poly.const 32).add s).add b)))
  have v := ((Poly.const 1).add (t.mul (((Poly.const 29).add s).add
    (((Poly.const 2).mul b).add (.const 1))))).add (.const 2)
  exact (((u.add (.const 1)).add (((Poly.const 2).mul (v.add (.const 10))).add
    (.const 8))).add c).add (.const 200)

theorem open_poly (a : Poly x) (b : Poly y) (s : Poly r) (k : Poly z) :
    Poly (fun w => openRate (x w) (y w) (r w) (z w)) := by
  have t := (Poly.const 46)
  have u := (Poly.const 24).add ((Poly.const (14*46)).mul ((Poly.const 2).mul a))
  exact ((((u.add ((Poly.const 2).mul (k.mul b))).add (t.mul s)).add
    ((t.mul ((Poly.const 2).mul s)).mul a)).add
    (t.mul (((Poly.const 20).mul s).add (.const 400))))

end

def deviceRate (f : System R Y) (w : ℕ) := f.price (Schedule.width exponent w)

def unit (f : System R Y) (q : ℕ → ℕ) (w : ℕ) :=
  let c := deviceRate f w
  let b := bits w
  let d := q w
  openRate b c (rate b c d) (spaceRate b) + queryRate b c d

theorem unit_poly (f : System R Y) {q : ℕ → ℕ} (a : Poly q) : Poly (unit f q) := by
  have c : Poly (deviceRate f) := comp (x := f.price) (y := bitCount exponent 8192) f.poly (growth exponent 8192)
  have s := rate_poly bits_poly c a
  exact (open_poly bits_poly c s (space_poly bits_poly)).add
    (((Poly.const 12).mul s).add (.const 132))

theorem uniform {q : ℕ → ℕ} (f : System R Y) (a : Poly q) :
    ∃ d : ℕ, ∀ {n m ℓ p : ℕ} {V : Type} {P : Log V R Y} {v : Kind}
      (h : Input n m ℓ p) (l : Local R n m) (σ : Complete f P n m ℓ p v),
      l.charge = q (Time.width n) →
      let π := account h l σ
      let U := (Time.width n+2)^d
      π.opening ≤ total n m ℓ p v * U ∧ π.price ≤ (t n m ℓ p).A * U ∧
      ∀ j ≤ ℓ, v = .short → π.descent j ≤ (t n m ℓ p).A*ℓ * U := by
  obtain ⟨d,bound⟩ := unit_poly f a
  refine ⟨d,?_⟩
  intro n m ℓ p V P v h l σ eq
  have e := bound (Time.width n)
  let π := account h l σ
  have eq' : unit f q (Time.width n) = openRate π.b (f.price π.h)
      (rate π.b (f.price π.h) l.charge) (spaceRate π.b) +
      queryRate π.b (f.price π.h) l.charge := by rw [eq]; rfl
  rw [eq'] at e
  have op := le_trans (Nat.le_add_right _ _) e
  have rq := le_trans (Nat.le_add_left _ _) e
  refine ⟨(opening h l σ).trans (Nat.mul_le_mul_left _ op),
    (price h l σ).trans (Nat.mul_le_mul_left _ rq),?_⟩
  intro j len eq
  subst v
  exact (descent h l σ j len).trans (Nat.mul_le_mul_left _ rq)

end GMP.Queries.Bounds
