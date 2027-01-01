import FastLDMI.Arms.Dag.Second

/-! # Scalar linear forms emitted by a two-column comparison -/
open Finset
namespace FastLDMI.Arms.Dag

inductive Term (I K : Type)
  | read (i : I)
  | mix (a : K) (x : Term I K) (b : K) (y : Term I K)

structure Symbol (I K : Type) where
  f : K
  e : Term I K
  r : I → K

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J : Finset I} {i j k a b : I} {φ : I → I}

namespace Term

def val (ρ : I → K) : Term I K → K
  | read i => ρ i
  | mix a x b y => a * val ρ x + b * val ρ y

def size : Term I K → ℕ
  | read _ => 1
  | mix _ x _ y => x.size+y.size+1

omit [Fintype I] [LinearOrder I] in
@[simp] theorem zero (x : Term I K) : x.val 0 = 0 := by
  induction x <;> simp_all [val]

omit [Fintype I] [LinearOrder I] in
theorem linear (x : Term I K) (ρ η : I → K) (a b : K) :
    x.val (a • ρ + b • η) = a * x.val ρ + b * x.val η := by
  induction x with
  | read => rfl
  | mix _ _ _ _ l r => simp only [val,l,r];ring

end Term

namespace Symbol

def atRow (ρ : I → K) (x : Symbol I K) : Col I K := ⟨x.f,x.e.val ρ,x.r⟩

def mask (x : Symbol I K) (s : Finset I) : Symbol I K :=
  ⟨x.f,x.e,fun i => if i ∈ s then 0 else x.r i⟩

def diff (x y : Symbol I K) (i : I) : Symbol I K :=
  let c := -(x.r i / y.r i)
  ⟨1*x.f+c*y.f,.mix 1 x.e c y.e,(1 : K) • x.r + c • y.r⟩

def minor (x y : Symbol I K) : Term I K := .mix (-y.f) x.e x.f y.e

section
omit [Fintype I]

theorem mask_at (x : Symbol I K) (s : Finset I) (ρ : I → K) :
    (x.mask s).atRow ρ = (x.atRow ρ).mask s := rfl

omit [LinearOrder I] in
theorem diff_at (x y : Symbol I K) (i : I) (ρ : I → K) :
    (x.diff y i).atRow ρ = (x.atRow ρ).difference (y.atRow ρ) i := rfl

omit [LinearOrder I] in
theorem minor_val (x y : Symbol I K) (ρ : I → K) :
    (x.minor y).val ρ =
      (x.atRow ρ).f*(y.atRow ρ).e - (y.atRow ρ).f*(x.atRow ρ).e := by
  simp only [minor,Term.val,atRow];ring

omit [LinearOrder I] in
theorem ordinary (A : Finset I) (x : Symbol I K) (ρ : I → K) :
    Ordinary A (x.atRow ρ) ↔ Ordinary A (x.atRow 0) := Iff.rfl

end
end Symbol

def view (M : I → Symbol I K) (ρ : I → K) := fun i => (M i).atRow ρ

def Direct (M : I → Symbol I K) := ∀ i, (M i).e = .read i

omit [LinearOrder I] [Fintype I] in
theorem Direct.e {M : I → Symbol I K} (d : Direct M) (i : I) (ρ : I → K) :
    (view M ρ i).e = ρ i := by simp [view,Symbol.atRow,d i,Term.val]

omit [Fintype I] in
theorem Climb.change {M : I → Symbol I K} {x : Symbol I K} {ρ η : I → K}
    (a : Climb (view M ρ) s (x.atRow ρ) w) :
    Climb (view M η) s (x.atRow η) w := by
  suffices ∀ z y : Col I K, z.r = y.r → ∀ t,
      Climb (view M ρ) s z t → Climb (view M η) s y t from
    this (x.atRow ρ) (x.atRow η) rfl w a
  intro z y e t b
  induction b generalizing y with
  | stop m => exact .stop (fun i n => by rw [← e];exact m _ n)
  | step g _ ih =>
    exact .step (by unfold High;rw [← e];exact g) (ih _ rfl)

end FastLDMI.Arms.Dag
