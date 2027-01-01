import FastLDMI.TS2.Gauge.Row

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Activation

structure Packet (P : Input V K) (h b : V) (f : V → K) : Prop where
  alt : Alt P.mat
  one : P.mate h = h
  two : P.mate b = b
  apart : h ≠ b
  idle : ∀ i, P.mat b i = 0
  zero : ∀ i, P.mate i = i → f i = 0

def admit (P : Input V K) (b : V) (f : V → K) :=
  replace P (P.mat - spoke b f)

def prices (q : V → ℤ) (b : V) (l : ℤ) := fun i => if i = b then -l else q i

def Floor (q : V → ℤ) (f : V → K) (l : ℤ) := ∀ i, f i ≠ 0 → l ≤ q i

def Offer (P : Input V K) (h b : V) (f : V → K) (S : Finset V) :=
  P.paired id S ∧ Reg (P.mat - spoke b f) (S ∆ {h,b})

namespace Packet
variable (a : Packet P h b₀ f) (d : Arbor.Forest P All y L)
include a

theorem checked : Alt (admit P b₀ f).mat := by
  constructor
  · intro i; change (P.mat - spoke b₀ f) i i = 0
    rw [sub_apply,a.alt.diag,(alternating ..).diag,sub_zero]
  intro i j
  change (P.mat - spoke b₀ f) i j = -(P.mat - spoke b₀ f) j i
  rw [sub_apply,sub_apply,a.alt.skew i j,(alternating ..).skew i j]
  ring

theorem singles : Singles (admit P b₀ f) {h,b₀} := by
  intro i v
  rcases mem_insert.mp v with rfl|p
  · exact a.one
  rw [mem_singleton.mp p];exact a.two

theorem new (q : V → ℤ) (l : ℤ) :
    Refresh P (P.mat - spoke b₀ f) q (prices q b₀ l) := by
  refine ⟨a.checked,?_,?_⟩
  · intro i j g w
    rw [sub_apply,Gauge.apart _ (fun v : i = b₀ => g (v ▸ a.two)) (fun v : j = b₀ => w (v ▸ a.two)),sub_zero]
  intro i n
  exact if_neg fun v : i = b₀ => n (v ▸ a.two)

include d

theorem zero_at (i : V) (m : P.mate i = i) : pull L f i = 0 := by
  rw [pull_at d m,a.zero i m]

theorem none (j : V) : y.B b₀ j = 0 := Gauge.idle d a.two a.idle j

theorem right (i : V) : y.B i b₀ = 0 := by
  have e : Alt y.B := d.toSurface.skew (Span.all _) a.alt
  rw [e.skew,a.none d,neg_zero]

theorem ready (p : Floor y.q (pull L f) l) :
    Arbor.Forest (admit P b₀ f) All
      (expose y (prices y.q b₀ l) (y.B + spoke b₀ (pull L f))) L := by
  rw [← border_change d a.two f]
  apply (a.new y.q l).fair rfl d
  rw [border_change d a.two f]
  have z := a.zero_at d _ a.two
  intro i j n
  rw [add_apply] at n
  change -prices y.q b₀ l i ≤ prices y.q b₀ l j
  by_cases c : i = b₀
  · subst i
    rw [a.none d,zero_add,atHead _ _ _ z] at n
    have g : j ≠ b₀ := fun h => n (h ▸ z)
    simpa [prices,g] using p j n
  by_cases r : j = b₀
  · subst j
    rw [a.right d,zero_add,atTail _ _ _ z] at n
    have := p i (neg_ne_zero.mp n)
    simpa [prices,c] using neg_le_neg this
  rw [Gauge.apart _ c r,add_zero] at n
  simpa [prices,c,r] using d.price _ _ trivial trivial n

end Packet

end Gauge

end
end FastLDMI.TS2
