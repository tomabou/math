import NR53.ScopeHeavy
import NR53.PinsLocal

/-! The virtual candidates selected at one page become the physical child requests. Reversing the two bits restores the pin-first convention. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Hubs Wedge Wedge.Recover Substitute.Pool
namespace Groups
variable {F H U : Type} [Field F] {N p : ℕ} {x : Deck}
  {D : Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {P s : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}

def targets (R : Hubs D H) (T : Finset U) (P s : Fin N → ℤ)
    (Q : H → Tagged F (Fin N) (Fin p)) : Channels F IDs ↥T N where
  p := P
  s := s
  pin i := R.hub (R.tag i)
  area i := {j | R.ofAxis j = R.tag i}
  price i := P (R.tip i)
  side i := s (R.tip i)
  member i v := Q (R.tag i) (chosen p v)

def tips (R : Hubs D H) (T : Finset U) (i : ↥T) := R.tip i

theorem port (i : ↥T × Bool) :
    Pins.ports (targets R T P s Q) (tips R T) i = R.port T (i.1,!i.2) := by
  rcases i with ⟨i,(_|_)⟩ <;> rfl

theorem inj (a : Function.Injective (R.port T)) :
    Function.Injective (Pins.ports (targets R T P s Q) (tips R T)) := by
  intro i j e
  rw [port,port] at e
  exact Prod.ext_iff.mpr (by simpa using a e)

theorem range :
    Set.range (Pins.ports (targets R T P s Q) (tips R T)) = Set.range (R.port T) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨_,(port _).symm⟩
  · rintro ⟨⟨j,(_|_)⟩,rfl⟩
    · exact ⟨(j,true),rfl⟩
    · exact ⟨(j,false),rfl⟩

theorem here (t : Wedge.confined R S T) {i} (e : i ∈ Set.range (R.port T)) : R.ofAxis i ∈ S := by
  obtain ⟨j,rfl⟩ := e
  rw [port_tag]
  exact t _ j.1.property

/-! On a typed page the scalar owner and grade tests characterize exactly the mathematical price class. -/
section
variable {i j : Fin N} {k : ℕ} {u : U}

section

structure Typed (x : Deck) (R : Hubs D H) (S : Set H) (P s : Fin N → ℤ) : Prop where
  size : N ≤ x.1
  gate : ∀ k < x.1, x.flex k = true → k < N
  openAt : ∀ i : Fin N, x.flex i.val = true ↔ R.ofAxis i ∈ S ∧ i ≠ R.hub (R.ofAxis i)
  owns : ∀ i : Fin N, R.ofAxis i ∈ S → x.owner i.val = (R.hub (R.ofAxis i)).val
  price : ∀ i : Fin N, R.ofAxis i ∈ S → x.grade i.val = P i
  bit : ∀ i : Fin N, R.ofAxis i ∈ S → s i = if x.row i.val then 1 else -1
  skip : ∀ i : Fin N, x.flex i.val = true → (x.bypass i.val = true ↔
    P (R.hub (R.ofAxis i)) + P i = 0 ∧ s (R.hub (R.ofAxis i)) + s i = 0)

namespace Typed
variable (d : Typed x R S P s)
include d

theorem axis (e : R.tag u ∈ S) : x.flex (R.tip u).val = true :=
  (d.openAt _).mpr ⟨e,R.diff u⟩

theorem pin (k : H) : x.flex (R.hub k).val = false := by
  rw [← Bool.not_eq_true,d.openAt,R.own]
  simp

theorem sides (a : R.ofAxis i ∈ S) (b : R.ofAxis j ∈ S) :
    x.row i.val = x.row j.val ↔ s j = s i := by
  rw [d.bit i a,d.bit j b]
  cases x.row i.val <;> cases x.row j.val <;> decide

theorem keys (a : R.ofAxis i ∈ S) (b : R.ofAxis j ∈ S) :
    x.owner i.val = x.owner j.val ↔ R.ofAxis j = R.ofAxis i := by
  rw [d.owns _ a,d.owns _ b,Fin.val_inj]
  exact ⟨fun e => by simpa [R.own] using congrArg R.ofAxis e.symm,fun e => by rw [e]⟩

theorem opposite (a : R.tag u ∈ S) (b : x.bypass (R.tip u).val = true) :
    x.row (R.tip u).val ≠ x.row (R.hub (R.tag u)).val := by
  intro e
  have g : R.ofAxis (R.hub (R.tag u)) ∈ S := by rw [R.own];exact a
  have m : s (R.hub (R.tag u)) + s (R.tip u) = 0 := ((d.skip _ (d.axis a)).mp b).2
  rw [(d.sides a g).mp e,d.bit _ a] at m
  split at m <;> omega

end Typed

end

/-! Expansion of one chosen direction includes all and only the eligible directions of that child. -/
namespace Typed
variable (d : Typed x R S P s)

include d

theorem band (e : R.tag u ∈ S) :
    Deck.Class x (R.tip u).val P s (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u}
      (P (R.tip u)) (s (R.tip u)) := by
  have a := d.axis e
  refine ⟨a,d.skip _ a,fun n => ?_⟩
  constructor
  · rintro ⟨m,t⟩
    simp only [Deck.fits,Bool.and_eq_true,decide_eq_true_eq] at t
    let j : Fin N := ⟨n,d.gate n m t.1.1.1.2⟩
    obtain ⟨b,r⟩ := (d.openAt j).mp t.1.1.1.2
    have y : R.ofAxis j = R.tag u := (d.keys e b).mp t.1.2
    refine ⟨j,rfl,y,by rwa [← y],?_,(d.sides e b).mp t.1.1.2⟩
    exact (d.price j b).symm.trans (t.2.symm.trans (d.price _ e))
  · rintro ⟨j,rfl,y,r,w,l⟩
    change R.ofAxis j = R.tag u at y
    have b : R.ofAxis j ∈ S := y.symm ▸ e
    have g := (d.openAt j).mpr ⟨b,by rwa [y]⟩
    refine ⟨j.isLt.trans_le d.size,?_⟩
    simp only [Deck.fits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨a,g⟩,(d.sides e b).mpr l⟩,(d.keys e b).mpr y⟩,by
      rw [d.price _ e,d.price _ b,w]⟩

end Typed

end

/-! Injective virtual ports give distinct selected pivots and tips, including in a page with fixed singletons. -/
section

theorem Typed.sites (d : Typed x R S P s) (t : Wedge.confined R S T)
    (u : Function.Injective (R.port T))
    (v : ∀ i : Fin N, x.used i.val = true → x.flex i.val = true → i ∈ Set.range (R.port T)) :
    Pins.Sites x (targets R T P s Q) (tips R T) := by
  refine ⟨?_,?_,fun i => d.pin _,fun i => d.owns _ (t _ i.property),
    fun i => d.band (t _ i.property),fun i => d.opposite (t _ i.property),?_⟩
  · exact fun i j e => congrArg Prod.fst (u (a₁:=(i,true)) (a₂:=(j,true)) e)
  · exact fun i j e => congrArg Prod.fst (u (a₁:=(i,false)) (a₂:=(j,false)) e)
  · intro k l a b
    let i : Fin N := ⟨k,d.gate k l b⟩
    obtain ⟨⟨j,(_|_)⟩,r⟩ := v i a b
    · exact ⟨j,congrArg Fin.val r⟩
    · have y : R.hub (R.tag j) = i := r
      have f : x.flex i.val = true := b
      rw [← y,d.pin] at f
      contradiction

open Pins
variable {z : Fin N → F} {B : Matrix (Bool ⊕ Fin N) (Bool ⊕ Fin N) F} {m : Grid F}

def zone (R : Hubs D H) (S : Set H) := Force.actual {i | R.ofAxis i ∈ S}

structure RegionFit (x : Deck) (R : Hubs D H) (S : Set H)
    (B : Matrix (Bool ⊕ Fin N) (Bool ⊕ Fin N) F) (m : Grid F) : Prop where
  zero : ∀ i ∈ zone R S, ∀ j ∈ zone R S, x.row (idAt i) = x.row (idAt j) → B i j = 0
  grid : ∀ i ∈ zone R S, ∀ j ∈ zone R S, x.row (idAt i) = true → x.row (idAt j) = false →
    m (x.num (idAt i)) (x.num (idAt j)) = B i j

theorem Typed.real (d : Typed x R S P s) (t : Wedge.confined R S T)
    (v : ∀ i, x.used (idAt i) = true ↔ i ∈ Force.actual (Set.range (R.port T)))
    (i : Bool ⊕ Fin N) (h : x.present (idAt i)) : i ∈ zone R S := by
  rcases i with i|i
  · trivial
  · rcases h with a|a
    · exact here t ((v (.inr i)).mp a)
    · exact ((d.openAt i).mp a).1

end

end Groups

end NR53.Recovery
