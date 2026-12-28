import GMP.Queries.Classes.Fund

/-!
# Charging the color dictionary callback

A callback sees only the slot and the current name, including
while a color is being renamed. Its contract applies to arbitrary
names. The width condition is needed for searches only.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

abbrev Read (R S : Type) := S × ℕ → Run (S × ℕ × Duo R)

variable {R S : Type} {b n c a : ℕ} {p : Handler (Row (Item R)) S}
  {A : Account (Row (Item R)) S} {g : Table R} {q : Read R S}
  {v y : Multiset (Row ℕ)} {f : Command (Row ℕ)}

def listener (q : Read R S) (p : Handler (Row (Item R)) S) : Handler (Row ℕ) S :=
  fun x =>
  Cost.bind (frame q (x.2,x.1,x.2.2.1)) fun u =>
  Classes.apply p ((u.1.1,u.2.2.1,u.2.2.2,u.1.2),u.2.1)

theorem listener_checked (s : Scalar Bit R) (r : Checked Bit q) (h : Checked Bit p) :
    Checked Bit (listener q p) := by certify_cost [apply_checked s h]

def listed (b : ℕ) (g : Table R) (A : Account (Row (Item R)) S) : Account (Row ℕ) S :=
  fun s x k => A s (stock b g x) k

theorem valid (l : Legal n v) (t : Legal n y) (step : Toggle f v y) : f.2.1 < n := by
  rcases f with ⟨flag,x⟩
  cases flag
  · change v = x ::ₘ y at step
    exact l.good x (by rw [step]; simp)
  · change y = x ::ₘ v at step
    exact t.good x (by rw [step]; simp)

theorem whole (step : Toggle f v y) (b : ℕ) (g : Table R) :
    Toggled f.1 (batch b (g f.2.1) f.2 (2*b)) (stock b g v) (stock b g y) := by
  rcases f with ⟨flag,x⟩
  cases flag
  · change v = x ::ₘ y at step
    subst v
    exact stock_cons _ _ _ _
  · change y = x ::ₘ v at step
    subst y
    exact stock_cons _ _ _ _

def Reads (q : Read R S) (A : Account (Row (Item R)) S) (n b : ℕ) (g : Table R) (a : ℕ) :=
  ∀ {s v k}, A s v k → ∀ i < n, (q (s,i)).1 = (s,b,g i) ∧ (q (s,i)).2 ≤ a

theorem funded (ready : Reads q A n b g a)
    (h : Funded p (Legal (n*(2*b))) A c) :
    Funded (listener q p) (Legal n) (listed b g A) (a+tariff b c+1) := by
  refine ⟨fun m l => l.shrink m,?_⟩
  intro s v y f k start l t ok
  obtain ⟨same,time⟩ := ready start f.2.1 (valid l t ok)
  obtain ⟨j,output,pay⟩ := run h start (stock_legal l b g) (stock_legal t b g) (whole ok b g)
  simp only [listener,Cost.bind,frame,same]
  exact ⟨j,output,by omega⟩

end GMP.Queries.Classes
