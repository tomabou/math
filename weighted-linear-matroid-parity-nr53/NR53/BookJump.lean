import NR53.BookFixed
import NR53.BookLookup

/-! Allocate a descendant a single time even though its direction may occur at many physical positions. Only selected headers request a subtree. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
variable {x : Deck} {z : Region} {f : ℕ → Option z.H}

def fee (z : Region) (δ : ℝ) (k : Option z.H) :=
  1 + ∑ y ∈ z.assign k, deposit δ z.M z.S z.Y y

theorem fee_nn (e : 0 < δ) (z : Region) (k : Option z.H) : 0 ≤ fee z δ k :=
  add_nonneg zero_le_one (sum_nonneg (fun _ _ =>
    zero_le_one.trans (deposit_one e _ _ _ _)))

theorem fee_cover (z : Region) (y : z.H) :
    (z.atNode y).time δ ≤ fee z δ (some y) :=
  le_add_of_nonneg_left zero_le_one

theorem fee_tip (z : Region) : fee z δ none = 1 := by simp [fee,Region.assign]

def atHeader (x : Deck) : Fin (x.n true) ⊕ Fin (x.n false) → ℕ :=
  Sum.elim (fun j => x.atSlot true j.val) (fun j => x.atSlot false j.val)

theorem header_inj (x : Deck) : Function.Injective (atHeader x) := by
  have one (b : Bool) (i j : Fin (x.n b)) (h : x.atSlot b i.val = x.atSlot b j.val) :
      i = j := Fin.ext ((enumerate_spec (x.take b) x.1).inject _ i.isLt _ j.isLt h)
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (one _ i j e)
  · have h : true = false := (Deck.taken i.isLt).2.2.symm.trans
      ((congrArg x.row e).trans (Deck.taken j.isLt).2.2)
    contradiction
  · have h : false = true := (Deck.taken i.isLt).2.2.symm.trans
      ((congrArg x.row e).trans (Deck.taken j.isLt).2.2)
    contradiction
  exact congrArg Sum.inr (one _ i j e)

theorem header_used (x : Deck) (k : Fin (x.n true) ⊕ Fin (x.n false)) :
    atHeader x k < x.1 ∧ x.used (atHeader x k) = true := by
  rcases k with i|i <;> exact ⟨(Deck.taken i.isLt).1,(Deck.taken i.isLt).2.1⟩

structure Shares (x : Deck) (z : Region) (f : ℕ → Option z.H) : Prop where
  live : ∀ i, (z.S i).Nonempty
  parent : ∀ i y, f i = some y → z.S y ⊂ z.S z.x
  separate : ∀ i < x.1, ∀ j < x.1, i ≠ j → x.used i = true → x.used j = true →
    ∀ y v, f i = some y → f j = some v → Disjoint (z.S y) (z.S v)

theorem Shares.assigned (h : Shares x z f) :
    z.Allocated δ (x.n true) (x.n false) (fee z δ ∘ f ∘ x.atSlot true)
      (fee z δ ∘ f ∘ x.atSlot false) := by
  have g := header_used x
  refine ⟨_,z.pieces (f ∘ atHeader x) (fun _ _ => h.parent _ _) ?_ h.live,?_⟩
  · intro i j e
    exact h.separate _ (g i).1 _ (g j).1 (fun p => e (header_inj x p)) (g i).2 (g j).2
  rintro (i|i) <;> exact le_rfl

end

/-! P.13. Read a routing record at a repeated pivot. Find the first layer touched by the test, and keep all its entries so linear cancellation is respected. The page header and all sizes remain fixed-width tuples. -/
def limit (a : Argument F) := 4 * (initial a + count a + 1)

def len (a : Argument F) := if size a < limit a then size a else limit a

def dispatch (a : Argument F) := !root a && decide (0 < a.1.2.1.2.2)

def earliest (a : Argument F) :=
  largest (fun i => !decide (a.2 i = 0)) (fun i => 0 - ((selector a i).1:ℤ)) (len a)

def mask (a : Argument F) (l : ℕ) :=
  tab 0 (len a) fun j => if (selector a j).1 = l then a.2 j else 0

def mapped (a : Argument F) (s : Selector) : Argument F :=
  ((a.1.1,(branch a,s.2,0),a.1.2.2),mask a s.1)

def route (a : Argument F) : Argument F :=
  let v := if dispatch a then mapped a (selector a (earliest a)) else a
  ((a.1.1,(branch a,v.1.2.1.2),v.1.2.2),v.2)

theorem route_root (h : root a = true) : route a = a := by
  simp [route,dispatch,h,branch]

theorem route_basic (h : a.1.2.1.2.2 = 0) : route a = a := by
  simp [route,dispatch,h,branch]

theorem route_on (h : dispatch a = true) :
    route a = mapped a (selector a (earliest a)) := by
  simp [route,h,mapped,branch]

theorem entry {i : ℕ} (h : i < len a) (v : a.2 i ≠ 0) :
    earliest a < len a ∧ a.2 (earliest a) ≠ 0 ∧
      (selector a (earliest a)).1 ≤ (selector a i).1 := by
  let g := fun j => !decide (a.2 j = 0)
  let w := fun j => 0 - ((selector a j).1:ℤ)
  have u : g i = true := by simp [g,v]
  obtain ⟨l,p⟩ := largest_spec g w _ i h u
  have e : largest g w (len a) = earliest a := rfl
  rw [e] at l p
  have s := largest_bound g w (len a)
  rw [e] at s
  simp [g] at l
  dsimp [w] at p
  exact ⟨by omega,l,by omega⟩

end Book

end NR53.Recovery
