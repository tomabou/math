import NR53.PageWidth
import NR53.BookBudget
import NR53.PageSize

/-! Selected masks can vary with the test. All their possible rows and branch slots nevertheless lie in the fixed tree budgets. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

section
variable {z : Region}

theorem active_flex {i : ℕ} (e : (x.booklets v u).flexibleAt b i) :
    i < x.n ∧ x.live i = true ∧ x.row i = b ∧
      (x.booklets v u).owner i = x.owner i := by
  have p : i < x.n := by
    by_contra r
    exact Bool.false_ne_true ((x.cards.after _ e.1 (le_of_not_gt r)).symm.trans e.2.2)
  obtain ⟨_,h,q⟩ := e
  have w : (x.booklets v u).2 i = x.card v x.ids i := x.cardAt ⟨i,p⟩
  rw [Deck.flex,w] at q
  rw [Deck.row,w] at h
  rw [Deck.owner,w]
  exact ⟨p,(Bool.and_eq_true_iff.mp q).1,h,rfl⟩

theorem running {i : ℕ} (p : i < x.n) (w : possible (x.here g v u t l) i) :
    x.live i = true := by
  have y : (x.booklets v u).2 i = x.card v x.ids i := x.cardAt ⟨i,p⟩
  change (x.booklets v u).used i = true ∨ (x.switches i).1 = 1 ∨ (x.switches i).1 = 2 at w
  by_contra e
  simp [Deck.used,y,Board.card,Board.switches,p,Board.chooseAt,e] at w

theorem Bound.quota (y : Bound x z) : Quota (x.here g v u t l) z x.key := by
  refine ⟨y.le,Nat.le_add_right _ _,le_rfl,fun i h p => ?_,?_,?_,?_⟩
  · exact (active_flex (x:=x) (v:=v) (u:=u) ⟨h,rfl,p⟩).1
  · rintro (_|_)
    · exact ⟨range x.n,by simpa using y.le,fun _ e =>
        mem_range.mpr (active_flex (x:=x) (u:=u) (v:=v) e).1⟩
    obtain ⟨A,a,f⟩ := y.heavy
    obtain ⟨C,c,k⟩ := y.other true
    refine ⟨A ∪ C,(card_union_le _ _).trans (Nat.add_le_add a c),?_⟩
    intro i e
    obtain ⟨p,r,g,_⟩ := active_flex (x:=x) (u:=u) (v:=v) e
    apply mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun t => k i p r g (fun v => t (f i p r g v)))
  · intro b
    obtain ⟨A,p,k⟩ := y.other b
    refine ⟨A,p,fun i e d => ?_⟩
    obtain ⟨q,r,h,s⟩ := active_flex (x:=x) (u:=u) (v:=v) e
    exact k i q r h (fun h => d (s.trans h))
  obtain ⟨C,c,k⟩ := y.other true
  refine ⟨insert x.key C,(card_insert_le _ _).trans (Nat.add_le_add_right c _),?_⟩
  intro i p e d f
  have r := running (x:=x) p d
  change i < x.n at p
  have w : (x.booklets v u).2 i = x.card v x.ids i := x.cardAt ⟨i,p⟩
  change (x.booklets v u).row i = true at e
  rw [Deck.row,w] at e
  by_cases o : x.owner i = x.key
  · refine mem_insert.mpr (.inl ?_)
    by_contra s
    change (x.booklets v u).flex i = true → (x.booklets v u).owner i = x.key → False at f
    rw [Deck.flex,Deck.owner,w] at f
    exact f (by simp [Board.card,r,Board.isHead,o,Ne.symm s]) o
  exact mem_insert.mpr (.inr (k i p r e o))

end

/-! Internal preconditions depend only on the reached record. Neither the raw test nor any other entry of the directory needs to be copied. -/
section
variable {z : Region} {a : Argument F}

def atSize (n : ℕ) (p : Page F) : Page F := ((n,p.1.2),p.2)

def HasParts {n : ℕ} {D : Skew.Family F (Fin n) U} (R : Hubs D H) (S : Set H)
    (p : Page F) : Prop :=
  ∃ d f ι, Parts (view (atSize n p)) R S d f ι

theorem transfer {D : Skew.Family F (Fin (Book.size a)) U} {R : Hubs D H}
    (v : HasParts R S (page a)) : ∃ d f ι, Parts a R S d f ι := by
  obtain ⟨d,f,ι,y⟩ := v
  refine ⟨d,f,ι,?_,?_,y.toScope,y.pure_inj,y.separatePos,y.side,y.recs,y.directSlot,
    y.fixed,y.low,y.singles,y.small,y.rows,y.cols,y.ltag,y.rtag,y.void⟩
  · exact ⟨y.internal,y.dim,y.r,y.c,y.pin,y.pos,y.left,y.right,y.zero,y.grid⟩
  · exact ⟨y.both,y.pure,y.shared,y.absent⟩

theorem transfer_quota {k : ℕ} (v : Quota (view (page a)) z k) : Quota a z k :=
  ⟨v.bound,v.min,v.max,v.openAt,v.all,v.light,v.rows⟩

theorem budgeted (h : Ready x R S) (y : Bound x z) (w : page a = x.inner g v u t l)
    {ref : ℕ → Option z.H}
    (b : Links (x.booklets v u) z ref)
    (m : Labels.initial a = z.m) (n : Labels.count a ≤ z.N) (p : Labels.branch a = true) :
    Budgeted a z ref := by
  have e : input a = x.panel g u := congrArg (fun p => p.2.1) w
  refine ⟨e.symm ▸ h.sized,e.symm ▸ y.prefix_bound,⟨x.key,transfer_quota ?_⟩,?_,m,n,p⟩
  · rw [w];exact y.quota
  · rw [sheet,w];exact b

end

end NR53.Packing
