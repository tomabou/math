import FastLDMI.Arms.Pairs

/-! # Saturated components and their contacts -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

structure Site (V K : Type) where
  zone : Finset V
  pivot : V
  normal : V → K

namespace Site
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s : Finset V} (X Y : Site V K) {r v : V → K}

def inside (v : V → K) := Supp X.zone v ∧ X.normal ⬝ᵥ v = 0

def off (r : V → K) := ∀ j ∈ X.zone, r j = r X.pivot * X.normal j

def orth (B : Matrix V V K) := ∀ v, X.inside v → Y.off (B *ᵥ v)

def feeds (B : Matrix V V K) := ¬Y.off (B X.pivot)

structure Active (h : V → V) (B : Matrix V V K) : Prop where
  whole : Whole h X.zone
  mem : X.pivot ∈ X.zone
  one : X.normal X.pivot = 1
  power : ∀ r, ¬ X.off r → hit h B X.zone X.normal r

variable {X Y}

omit [DecidableEq V] in
theorem off.silent (a : X.off r) (k : X.inside v) : r ⬝ᵥ v = 0 := by
  rw [dotProduct_comm,support_dot k.1 (w := r X.pivot • X.normal) a,dotProduct_comm,
    smul_dotProduct,k.2,smul_zero]

omit [DecidableEq V] [Fintype V] in
theorem off.zero (X : Site V K) : X.off 0 := fun _ _ => (zero_mul _).symm

omit [DecidableEq V] [Fintype V] in
theorem off.add {p q : V → K} (m : X.off p) (n : X.off q) : X.off (p+q) :=
  fun j u => by rw [Pi.add_apply,Pi.add_apply,m _ u,n _ u,add_mul]

omit [DecidableEq V] [Fintype V] in
theorem off.smul {p : V → K} (m : X.off p) (c : K) : X.off (c • p) :=
  fun j u => by simp only [Pi.smul_apply,smul_eq_mul,m _ u,mul_assoc]

omit [DecidableEq V] [Fintype V] in
theorem off.total {I : Type} (t : Finset I) {p : I → V → K} (m : ∀ i ∈ t, X.off (p i)) :
    X.off (∑ i ∈ t, p i) := by
  intro j n
  rw [Finset.sum_apply,Finset.sum_apply,sum_mul]
  exact sum_congr rfl fun i u => m i u j n

omit [DecidableEq V] in
theorem Active.inside {t : Finset V} (m : t ⊆ X.zone) (q : flat B t X.normal v) :
    X.inside v :=
  ⟨q.1.1.mono m,q.2⟩

theorem Active.iff (a : X.Active h B) (c : Clean h B s) (l : X.zone ⊆ s) (r : V → K) :
    hit h B X.zone X.normal r ↔ ¬ X.off r := by
  refine ⟨?_,a.power _⟩
  rintro ⟨t,n,w,test⟩ m
  have b := c.broken (n.trans l) w (nonempty_of_test test)
  exact (b.signal _ _).mp test (m.silent (inside n (b.flat _)))

omit [DecidableEq V] in
theorem orth.missed (a : X.orth Y B) (e : ¬Y.feeds X B) (m : X.inside v)
    {j : V} (n : j ∈ Y.zone) : (B *ᵥ v) j = 0 := by
  rw [a _ m j n]
  have z : (B *ᵥ v) Y.pivot = 0 := (not_not.mp e).silent m
  rw [z,zero_mul]

omit [DecidableEq V] in
theorem Active.aligned (a : X.Active h B)
    (g : ∃ c : K, ∀ j ∈ X.zone, r j = c * X.normal j) : X.off r := by
  obtain ⟨c,e⟩ := g
  intro j m
  rw [e j m,e _ a.mem,a.one,mul_one]

end Site
end FastLDMI.Arms
