import NR53.StemProgram

/-! A local specification accepts any valid responses for the selected children. The choice of each test remains inside the scalar substitution code. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}
variable {x : Deck} {r : V → Fin N}
open Substitute
variable {D : Grid F} {n p : ℕ} {C : Labels.Return F → Prop}

section

def test (c : Channels F IDs V N) (i : V) (z : Mem F) :=
  Query c.p c.s (c.pin i) (c.area i) (c.price i) (c.side i) (atN N z)

def returned (c : Channels F IDs V N) (i : V) (z : Mem F) (y : Labels.Return F) :=
  c.correct i y ∧ atN N z ⬝ᵥ atN N y.2.1 = 1

def Replies (c : Channels F IDs V N) (r : V → Fin N) (g : ReplyFn F) :=
  ∀ i z, test c i z → returned c i z (g (r i).val z)

def callbacks (x : Deck) (g : ReplyFn F) (b : Bool) : Child F IDs :=
  fun j => g (x.atSlot b j)

variable [DecidableEq F]

structure Job (x : Deck) (c : Channels F IDs V N) (r : V → Fin N)
    (D : Grid F) (p n : ℕ) (C : Labels.Return F → Prop) : Prop extends Sites x c r where
  solve : ∀ g, Replies c r g →
    Proper (x.pool true F) (x.pool false F) (x.table D) noneChosen noneChosen
      (callbacks x g true) (callbacks x g false) ∧
    ∀ o, Pool.Solved (x.pool true F) (x.pool false F) (x.table D) noneChosen noneChosen
      (callbacks x g true) (callbacks x g false) o →
      C (Pins.response x D p N n o)

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem Replies.accept {K Z : Type} [AddCommGroup Z] [Module F Z]
    {M : Meaning F IDs V K Z} {f : K → ℕ} {g : ReplyFn F}
    (h : Replies c r g) (d : ∀ i, f (M.site i) = (r i).val)
    (y : ∀ i, c.member i noneChosen 0 0 1 1) :
    Deck.Responds x f c M (callbacks x g) := by
  intro b j _ i e
  refine ⟨y i,fun z t => ?_⟩
  have u := h i z t
  rw [d i] at e
  rw [e] at u
  exact u

omit [DecidableEq V] [Fintype V] in
theorem Job.live (a : Job x c r D p n C) {b : Bool} {k : ℕ} {z : Mem F}
    (d : k < x.n b) (u : Substitute.value (x.t b) k (x.pool b F).o z (x.pool b F).start = 1)
    (v : (x.pool b F).needs k z = true) :
    ∃ i, (r i).val = x.atSlot b k ∧ test c i ((x.pool b F).pull k z) := by
  have h := (Deck.allowed F d).symm.trans (Bool.and_eq_true_iff.mp v).1
  obtain ⟨i,l⟩ := a.chosen _ (Deck.taken d).1 (Deck.taken d).2.1 h
  have j := a.classes i
  rw [l] at j
  exact ⟨i,l,(j.band d).test u⟩

end

/-! A normalized physical shot suffices for a parent, and the constant-time single-ID operation has exactly that property at ordinary pairs. -/
section
variable [DecidableEq F] {W : Type} {p : ℕ} {u : Mem F}
  {Q : Tagged F (Fin N) (Fin p)} {y : Labels.Return F}

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem from_shot (h : test c i u)
    (t : Shot (Q (chosen p y.2.2)) (c.pin i) (atN N u) y.1 (atN N y.2.1))
    (q : Realizes c.p c.s (forget Q) (stars F (c.pin i) (c.area i)))
    (m : ∀ v, Q (chosen p v) = c.member i v) : returned c i u y := by
  refine ⟨?_,t.unit⟩
  have e := t.named q h
  rw [m] at e
  exact e

end

end NR53.Recovery.Pins
