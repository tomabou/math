import NR15.Flag.Shortest
import NR53.TierRoot

/-! T0 at a priced root. Unlike the two-test gate, this one-step
routine allows any number of surviving free singletons. It returns
one shortest successful exchange or certifies that every feasible
option leaves the full set of singletons untouched. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consume
open NR53 Rack Matrix Finset Ordinary Skew Fan Loom
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Loom F} {n r : ℕ}

def run (x : Loom F) := Shortest.ask x.state
def answer (x : Loom F) := (run x).2
def changed (x : Loom F) := (run x).1

theorem query (p : 0 < x.r) : Shortest.Result x.state (run x) :=
  Shortest.result (valid x.tray x.sized) p

theorem exit (p : 0 < x.r) : x.From 0 (answer x) := (query p).exits

theorem singleton (p : 0 < x.r) (h : changed x = true) :
    x.profit (answer x) = 1 := by
  have a := (query p).gained (valid x.tray x.sized)
  unfold changed at h
  rw [ite_eq_left h] at a
  change _ - _ = _
  exact (congrArg (· - (pairsAt x.baseInput x.start).card) a).trans
    (Nat.add_sub_cancel_left _ _)

theorem count (p : 0 < x.r) (h : changed x = true) :
    (x.left (answer x)).card + 2 = x.s := by
  simpa only [singleton p h,mul_one] using (exit p).volume

theorem shortest (p : 0 < x.r) (y : Answer) (v : x.From 0 y)
    (c : x.profit y = 1) : x.length (answer x) ≤ x.length y := by
  have a : x.length (answer x) =
      Shortest.length x.state (answer x) := by
    rw [Loom.length,Shortest.length,show pairsAt x.state.1 x.state.2 =
      givenPairs x.p x.k from given_mask x.tray]
    rfl
  have u : (unitsAt x.baseInput x.start \ unitsAt x.baseInput y).card = 2 := by
    have j := card_sdiff_add_card_eq_card v.units
    have l : (unitsAt x.baseInput x.start).card = x.s :=
      (congrArg Finset.card (loose_mask x.tray)).trans (loose_count x)
    have e := v.volume
    rw [c,mul_one] at e
    change (unitsAt x.baseInput y).card + 2 = _ at e
    omega
  rw [a,Loom.length,← show pairsAt x.state.1 x.state.2 =
    givenPairs x.p x.k from given_mask x.tray]
  exact (query p).lower _ _ ⟨v.valid,v.units,u⟩

section
variable {J : Type} [Fintype J] [DecidableEq J]
  {d : Fan J (Fin x.a) (Fin x.h)} {B : Matrix J J F}
  {m : Format J (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}

theorem offered (v : Describes x d o a m) (alt : Alt B) (p : 0 < x.r) :
    Offered a B (answer x) := v.offered alt (exit p)

theorem exhausted (v : Describes x d o a m) (alt : Alt B) (p : 0 < x.r)
    (h : changed x = false) :
    answer x = x.start ∧ ∀ V, a.reaches B V → V = loose x.r x.k := by
  obtain ⟨eq,b⟩ := (query p).failure h
  have e : x.left (answer x) = loose x.r x.k := by
    rw [show answer x = x.start from eq]
    exact loose_mask x.tray
  have q : Best (x.baseInput,answer x) := by rw [show answer x = x.start from eq]; exact b
  obtain ⟨_,_,_,l⟩ := v.decode alt (offered v alt p).sub (exit p).valid q
  refine ⟨eq,fun V u => eq_of_subset_of_card_le u.1 ?_⟩
  rw [← e]
  exact l V u

theorem test (v : Describes x d o a m) (alt : Alt B) (p : 0 < x.r) :
    changed x = true ↔ ∃ V, a.reaches B V ∧ V.card < x.s := by
  constructor
  · intro h
    have w := offered v alt p
    exact ⟨_,⟨w.sub,x.pureChoices (answer x),x.picked (answer x),w.options,w.regular⟩,
      by have := count p h; omega⟩
  · rintro ⟨V,u,l⟩
    by_contra! h
    have e := (exhausted v alt p (Bool.eq_false_iff.mpr h)).2 V u
    rw [e,loose_count] at l
    omega
end


/-- The number of rows depends on the designated-side candidates,
groups and remaining singletons. The other side appears only in the
width of the array. -/
structure Shape (x : Loom F) (n r : ℕ) : Prop where
  positive : 0 < x.s
  small : x.s ≤ r
  dark : x.b ≤ r
  groups : x.h ≤ r
  axis : x.a ≤ n
  plain : x.c ≤ n
  order : r ≤ n

theorem Shape.pos (v : Shape x n r) : 0 < x.r := v.positive.trans_le (Nat.le_add_left ..)
theorem Shape.tall (v : Shape x n r) : x.r ≤ 5*r := by
  have := v.small
  have := v.dark
  have := v.groups
  unfold Loom.r Loom.k
  omega
theorem Shape.wide (v : Shape x n r) : x.p ≤ 5*n := by
  have := v.axis
  have := v.plain
  have := v.dark
  have := v.groups
  have := v.order
  unfold Loom.p
  omega

theorem paid_run (x : I → Loom F) (p : ∀ i, 0 < (x i).r) :
    Paid F x (fun i => run (x i)) (fun i => HI.runTime (x i).baseInput) := by
  have l := HI.load_bound (fun i => (x i).state)
  have u := prepared x l.budget (fun i => ⟨l.rows i,l.cols i,l.box i⟩)
  exact u.seq (Shortest.paid_ask _ (fun i => valid (x i).tray (x i).sized) p)

def cost (n r : ℕ) := 8 * Shortest.rate (5*n) (5*r)

theorem paid_cost (x : I → Loom F) (n r : I → ℕ)
    (v : ∀ i, Shape (x i) (n i) (r i)) :
    Paid F x (fun i => run (x i)) (fun i => cost (n i) (r i)) :=
  (paid_run x fun i => (v i).pos).mono fun i =>
    Shortest.price (x:=(x i).state) (v i).pos (v i).tall (v i).wide
      (Nat.mul_le_mul_left 5 (v i).order)

end NR15.Flag.Consume

