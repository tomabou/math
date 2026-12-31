import Rank2.Prime.FaceAction

/-! Testing every constant-size relation on the union of two child-parent pairs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}

abbrev Rooted (d m : ℕ) := Both (Source d m) (Refs m)
abbrev TestTree (d m : ℕ) := Code (Rooted d m) (PrimeReply m)
abbrev Four := Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev Index (m : ℕ) := Fin m × Fin m × Four

def base (τ : Fin m → Fin m) (i j : Fin m) : Fin 4 → Fin m := ![i,j,τ i,τ j]

def pick (τ : Fin m → Fin m) (a : Index m) := base τ a.1 a.2.1

def issue (W : Cells m K) (p τ : Fin m → Fin m) (a : Index m) :=
  let f := pick τ a
  let t := a.2.2
  error W p (f t.1) (f t.2.1) (f t.2.2.1) (f t.2.2.2)

theorem found (τ : Fin m → Fin m) (i j : Fin m) (h : k ∈ cover τ i j) :
    ∃ t, base τ i j t = k := by
  simp only [cover,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩

omit [DecidableEq K] in
theorem plates (h : ∀ a, ¬issue W p τ a) : Plates W p τ := by
  intro x y
  have hh (i j k l : Fin m) (hi : i ∈ cover τ x y) (hj : j ∈ cover τ x y)
      (hk : k ∈ cover τ x y) (hl : l ∈ cover τ x y) : ¬error W p i j k l := by
    obtain ⟨a,rfl⟩ := found τ x y hi
    obtain ⟨b,rfl⟩ := found τ x y hj
    obtain ⟨c,rfl⟩ := found τ x y hk
    obtain ⟨d,rfl⟩ := found τ x y hl
    exact h (x,y,a,b,c,d)
  constructor
  · intro i j k hi hj hk e f hn
    by_contra h
    exact hh i j k k hi hj hk hk ⟨e,.inl ⟨f,.inr ⟨hn,h⟩⟩⟩
  · intro i j k hi hj hk e f g
    by_contra h
    exact hh i j k k hi hj hk hk ⟨e,.inl ⟨f,.inl ⟨g,h⟩⟩⟩
  intro i j k l hi hj hk hl e f hd hv hu
  by_contra h
  exact hh i j k l hi hj hk hl ⟨e,.inr ⟨hu,hv,f,hd,h⟩⟩

omit [DecidableEq K] in
theorem low_tree (hr : Ready g h z W) (p q σ τ : Fin m → Fin m) :
    Low g h (Rooted d m) (((z,W),p,q),σ,τ) :=
  ⟨refs_low hr p q,fun _ => trivial,fun _ => trivial⟩

def tree (d m : ℕ) : Code (Rooted d m) (Track m) := .seq .snd .snd
def vertex (d : ℕ) (a : Index m) (t : Fin 4) : SelectV (Rooted d m) m :=
  ![.addr a.1,.addr a.2.1,.atIdx (tree d m) a.1,.atIdx (tree d m) a.2.1] t

theorem vertex_eq (z : Fin d → K) (W : Cells m K) (p q σ τ : Fin m → Fin m)
    (a : Index m) (t : Fin 4) :
    val (vertex d a t) (((z,W),p,q),σ,τ) = pick τ a t := by fin_cases t <;> rfl

theorem vertex_cap (d : ℕ) (a : Index m) (t : Fin 4) : cap (vertex d a t) ≤ 5 := by
  fin_cases t
  · exact (show 1 ≤ 5 by decide)
  · exact (show 1 ≤ 5 by decide)
  · exact (show 5 ≤ 5 by decide)
  exact (show 5 ≤ 5 by decide)

def rowT (d m : ℕ) : Code (Rooted d m) (TableW m) := .seq .fst (row d m)
def nonT (d m : ℕ) : Code (Rooted d m) (Track m) := .seq .fst (non d m)

def errorF (d m : ℕ) (i j k l : SelectV (Rooted d m) m) : Code (Rooted d m) Flag :=
  let Y := rowT d m
  both (edge Y i k) (either
    (both (edge Y k j) (either
      (both (edge Y i j) (Atomic.fail (triF Y i j k (.read (nonT d m) k))))
      (both (far Y i j) (opposite (.isZero (thirdF Y i j k))))))
    (both (.isZero (getH Y k j)) (both (.isZero (getH Y i l)) (both (edge Y l j)
      (both (lockedF Y i j) (opposite (.isZero (fourthF Y i j k l))))))))

def testIssue (d : ℕ) (a : Index m) :=
  let t := a.2.2
  errorF d m (vertex d a t.1) (vertex d a t.2.1) (vertex d a t.2.2.1) (vertex d a t.2.2.2)

end Scan

end Rank2.Prime
