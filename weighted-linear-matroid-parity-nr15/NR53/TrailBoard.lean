import NR53.TrailStep
import NR53.Mount

/-! A board may change coordinates within a single ordinary pair. It suffices to model every set containing entire pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}
variable {L : Set V} {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}
variable {b : I → I} {M : Matrix I I F → Matrix I I F}
variable {T : Board F I E V}
namespace Board

def Saturated (root : I → I) (S : Set I) :=
  ∀ i k, root i = root k → (i ∈ S ↔ k ∈ S)

structure Sound (T : Board F I E V) (D : Trail V) (s w : I → ℤ) (root a : I → I) (p : I → ℤ)
    (M : Matrix I I F → Matrix I I F) : Prop where
  fits : T.toFieldBook.Projected D s root
  pairFee : ∀ i k, i ≠ k → root i = root k →
    T.fee (T.names.first i) + T.fee (T.names.first k) = w i + w k
  original : ∀ i, T.anchor (T.names.first i) = i
  center : ∀ i, T.anchor (T.port i) = i
  pair : ∀ e, T.anchor (T.names.extra e false) = T.anchor (T.names.extra e true)
  cover : ∀ i k, root i = root k → a i = a k
  held : ∀ e, ∀ x ∈ T.cuts.part e, ∀ y ∈ T.cuts.part e, a (T.anchor x) = a (T.anchor y)
  inside : ∀ x y, T.mat x y ≠ 0 → a (T.anchor x) = a (T.anchor y)
  sign : ∀ i, T.side (T.port i) = s i
  price : ∀ i, T.fee (T.port i) = p i + D.depth (T.port i)
  parity : ∀ x, (T.fee x - D.depth x) % 2 = p (T.anchor x) % 2
  models : ∀ B : Matrix I I F, Alt B → ∀ S : Set I, Saturated root S →
    (NonsingularOn (T.mat + plug T.port B) (T.names.keep S) ↔ NonsingularOn (M B) S)

theorem start_sound (s w : I → ℤ) (root : I → I) :
    (initial F s w).Sound (Trail.blank I) s w root root w id := by
  have b := initial_valid (F:=F) s w root
  refine ⟨?_,fun _ _ _ _ => rfl,b.original,b.center,b.pair,b.cover,b.held,b.inside,b.sign,
    fun _ => (add_zero _).symm,fun _ => by simp [initial,Trail.depth,Trail.blank],
    fun B h S _ => b.models B h S⟩
  refine ⟨b.fits.realSide,b.fits.together,fun _ _ _ => rfl,b.fits.signs,b.fits.across,
    b.fits.raised,b.fits.split,b.fits.nested,b.fits.alt,fun _ _ h => (h rfl).elim,?_,?_⟩
  · intro i _;simp [Cuts.depth,initial,Trail.depth,Trail.blank]
  intro i j _ _;simp [Cuts.dist,initial,Trail.dist,Trail.blank]

/-! Installing an entire legal block of contacts retains the inequalities on the uncompressed distances. -/
section
variable (h : T.Sound D s w root a p M)

include h

omit [DecidableEq I] in
theorem Sound.coarsen (q : ∀ i k, a i = a k → b i = b k) :
    T.Sound D s w root b p M where
  fits := h.fits
  pairFee := h.pairFee
  original := h.original
  center := h.center
  pair := h.pair
  cover := fun i k e => q i k (h.cover i k e)
  held := fun e x u y v => q _ _ (h.held e x u y v)
  inside := fun x y v => q _ _ (h.inside x y v)
  sign := h.sign
  price := h.price
  parity := h.parity
  models := h.models

omit [DecidableEq I] in
theorem Sound.contacts (q : Legal s p C) : (T.install C).toFieldBook.Projected D s root := by
  refine ⟨h.fits.realSide,h.fits.together,h.fits.paired,h.fits.signs,h.fits.across,
    h.fits.raised,h.fits.split,h.fits.nested,h.fits.alt.add (q.alt.plug T.port),?_,h.fits.depth,h.fits.dist⟩
  intro x y g
  change T.mat x y + plug T.port C x y ≠ 0 at g
  by_cases e : T.mat x y = 0
  · rw [e,zero_add] at g
    obtain ⟨i,k,rfl,rfl,v⟩ := plug_hit g
    obtain ⟨m,u⟩ := q.price i k v
    change T.side (T.port i) + T.side (T.port k) = 0 ∧
      D.dist (T.port i) (T.port k) ≤ T.fee (T.port i) + T.fee (T.port k)
    rw [h.sign,h.sign,h.price,h.price]
    have := D.via (T.port i) (T.port k)
    omega
  exact h.fits.legal x y e

omit [DecidableEq I] in
theorem Sound.localize (q : Legal s p C) (r : ∀ i k, C i k ≠ 0 → a i = a k) :
    (T.install C).Sound D s w root a p (fun B => M (C+B)) := by
  refine ⟨h.contacts q,h.pairFee,h.original,h.center,h.pair,h.cover,h.held,?_,
    h.sign,h.price,h.parity,?_⟩
  · intro x y g
    change T.mat x y + plug T.port C x y ≠ 0 at g
    change a (T.anchor x) = a (T.anchor y)
    by_cases e : T.mat x y = 0
    · rw [e,zero_add] at g
      obtain ⟨i,k,rfl,rfl,v⟩ := plug_hit g
      rw [h.center,h.center]
      exact r i k v
    exact h.inside x y e
  · intro B v S rS
    change NonsingularOn (T.mat + plug T.port C + plug T.port B) _ ↔ _
    rw [add_assoc,← plug_sum]
    exact h.models (C+B) (q.alt.add v) S rS

end

end Board

end NR53.Phys
