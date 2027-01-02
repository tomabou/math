import NR15.Root.Capped
import NR15.Cost.Prefix

/-! Doubling visits, including the unsuccessful terminal cap. We keep
the exact list of committed supports for comparison with root updates. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff

variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {c : Fin p → ℤ} {B J K : Selection p}
  {S T U : Selection r} {G g n : ℕ} {l : List ℕ} {ds : List (Selection p)}

inductive Rounds (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r e) :
    Selection p → Selection r → ℕ → Selection p → Selection r →
    List ℕ → List (Selection p) → Prop where
  | last {B J : Selection p} {S T : Selection r} {G g : ℕ} (out : Capped A (markedCost c B) D B S J T G g)
      (done : g < G ∨ r ≤ 2*G) :
      Rounds A c D B S G J T [G] [B ∆ J]
  | more {B J K : Selection p} {S T U : Selection r} {G : ℕ} {l : List ℕ} {ds : List (Selection p)} (out : Capped A (markedCost c B) D B S J T G G)
      (rest : Rounds A c D J T (2*G) K U l ds) :
      Rounds A c D B S G K U (G::l) ((B ∆ J)::ds)

structure Settled (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (S : Selection r) (G : ℕ) (K : Selection p) (U : Selection r)
    (l : List ℕ) (ds : List (Selection p)) : Prop where
  cut : Cut A (markedCost c B) D B S K U
  closed : Closed A (markedCost c B) D B S K U
  caps : Cost.Doubles G l (S.card - U.card)
  same : ds.length = l.length
  support : ∀ d ∈ ds, d ⊆ B ∆ K
  separate : ds.Pairwise Disjoint
  total : lengths ds = (B ∆ K).card

theorem Rounds.settled (h : Feasible A (markedCost c B) D B S)
    (a : Rounds A c D B S G K U l ds) : Settled A c D B S G K U l ds := by
  induction a with
  | @last B J S T G g out done =>
    have e : S.card - T.card = 2*g := by have := (out.gain h).2.1; omega
    refine ⟨out.toCut,done.elim out.stop (out.all h),?_,rfl,?_,by simp,by simp [lengths]⟩
    · rw [e]
      exact .last out.bounded
    simp
  | @more B J K S T U G l ds out _ ih =>
    have a := ih (out.toCut.feasible h)
    obtain ⟨dis,eq,len⟩ := out.toCut.nonrepeat h a.cut.tie
    refine ⟨out.toCut.append h a.cut,
      (out.toCut.append_closed h a.cut).mp a.closed,?_,by simp [a.same],?_,?_,?_⟩
    · have e : S.card - U.card = 2*G + (T.card - U.card) := by
        have := (out.gain h).2.1
        have := card_le_card a.cut.tie.sub
        omega
      rw [e]
      exact .more a.caps
    · intro d hd
      rw [eq]
      rcases List.mem_cons.mp hd with rfl|g
      · exact subset_union_left
      exact Subset.trans (a.support d g) subset_union_right
    · exact List.pairwise_cons.mpr ⟨fun d g => dis.mono_right (a.support d g),a.separate⟩
    · change (B ∆ J).card + lengths ds = _
      rw [a.total,len]

theorem Rounds.paid (h : Feasible A (markedCost c B) D B S)
    (a : Rounds A c D B S 1 K U l ds) :
    Cost.roots l ≤ 4*Real.sqrt (1+((S.card-U.card:ℕ):ℝ)) ∧
      l.sum ≤ 1+(S.card-U.card) ∧ lengths ds = distance B K :=
  ⟨(a.settled h).caps.bounds.1,(a.settled h).caps.bounds.2,
    (a.settled h).total.trans (card_diff _ _)⟩

def atBasis (B : Selection p) (S : Selection r) (D : Prices r e) (v : ℕ) :
    Snapshot r p e := ⟨B,S,B,D,v⟩

def markBill (B K : Selection p) : Counts :=
  ⟨0,0,(K \ B).card,(B \ K).card,0⟩

theorem markBill.total (B K : Selection p) :
    (markBill B K).added + (markBill B K).removed = (B ∆ K).card := by
  rw [card_diff]
  exact Nat.add_comm _ _

theorem watch (_h : Feasible A (markedCost c B) D K U) (v : ℕ) :
    Snapshot.Action A c ⟨K,U,B,D,v⟩ (atBasis K U D v) (markBill B K) := by
  have act := Snapshot.Action.watch (A := A) (c := c)
    (X := (⟨K,U,B,D,v⟩ : Snapshot r p e)) (B ∆ K)
  simpa only [align_diff,atBasis,markBill] using act

theorem Cut.commit (h : Feasible A (markedCost c B) D B S)
    (a : Cut A (markedCost c B) D B S K U) (v : ℕ) :
    Snapshot.Prefix A c (atBasis B S D v) (atBasis K U D v) (markBill B K) := by
  have p := Snapshot.Prefix.start (A := A) (c := c) (X := atBasis B S D v) h
  have q := Snapshot.Prefix.more p (Snapshot.Action.tie a.tie)
  simpa only [Counts.append,Counts.zero,markBill,zero_add] using q.more (watch (h.exchange a.tie) v)

theorem Rounds.commit (h : Feasible A (markedCost c B) D B S)
    (a : Rounds A c D B S G K U l ds) (v : ℕ) :
    Snapshot.Prefix A c (atBasis B S D v) (atBasis K U D v) (markBill B K) ∧
      (markBill B K).added + (markBill B K).removed = lengths ds ∧
      Feasible A (markedCost c K) D K U ∧ NoNeutral A (markedCost c K) D K U ∧
      Exhausted A (markedCost c K) D K U := by
  have u := a.settled h
  exact ⟨u.cut.commit h v,(markBill.total B K).trans u.total.symm,u.cut.feasible h,
    u.cut.noNeutral h,(u.cut.exhausted h).mp u.closed⟩

theorem Rounds.initial (h : Feasible A (markedCost c B) D B S)
    (a : Rounds A c D B S 1 K U l ds) (v : ℕ) :
    Cost.High A c (atBasis B S D v) (atBasis K U D v) (markBill B K) l :=
  .init (a.commit h v).1 (a.settled h).caps

end NR15.Root
