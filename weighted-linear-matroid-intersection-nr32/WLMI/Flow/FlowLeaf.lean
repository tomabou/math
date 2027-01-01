import WLMI.Flow.FlowRate

/-! # Composition of exact search semantics and stream sizes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

def Raw (S : Finset V) (p : List (Tok V)) := ∀ e ∈ p, localAt S e → e.1 = 0

def Witness (S : Finset V) (p : List (Tok V)) :=
  ∀ i ∈ S, took {i} p = [] ∨ (took {i} p).head? = some (enter i)
def Outside (S : Finset V) (p q : List (Tok V)) :=
  ∀ T, Disjoint T S → took T q = took T p

inductive Capped (h : ℕ) : List (Tok V) → Prop
  | last {e : Tok V} (k : 5+h ≤ e.1) : Capped h [e]
  | more {p : List (Tok V)} {e : Tok V} (g : Capped h p) : Capped h (e::p)

theorem Capped.low (f : Capped h p) (k : d ≤ h) : Capped d p := by
  induction f with
  | last => exact .last (by omega)
  | more _ ih => exact .more ih

theorem Capped.head (f : Capped h (e::p)) : (p = [] ∧ 5+h ≤ e.1) ∨ Capped h p := by
  cases f with
  | last g => exact .inl ⟨rfl,g⟩
  | more g => exact .inr g

theorem Raw.sub (r : Raw S p) (s : A ⊆ S) : Raw A p :=
  fun e he a => r e he ⟨a.1,s a.2⟩

theorem Raw.byView (r : Raw S p) (k : took S q = took S p) : Raw S q := by
  intro e he a
  have hy : e ∈ took S q := List.mem_filter.mpr ⟨he,decide_eq_true a⟩
  rw [k] at hy
  exact r e (List.mem_filter.mp hy).1 a

theorem Raw.noExit (r : Raw S p) : ∀ e ∈ visible p, e.1 = 2 → e.2 ∉ S := by
  intro e he a b
  have := r e (List.mem_filter.mp he).1 ⟨by omega,b⟩
  omega

structure Shape (G : V → List V) (S : Finset V) (h : ℕ) (p q : List (Tok V)) : Prop where
  run : ∃ B, Run G S S (visible p) (visible q) B
  puff : Puff h p q
  away : Outside S p q
  seen : Witness S q
  len : q.length ≤ p.length + (h+2)*S.card + h*vol S q
  size : ∀ T, vol T q ≤ vol T p + (h+2)*(S∩T).card
  last : ∀ d ≥ h, Capped d p → Capped d q

structure Crossing (G : V → List V) (H L : Finset V) (h : ℕ)
    (p q : List (Tok V)) : Prop where
  lift : ∀ z D, Run G L L (visible q) z D → Run G L L (expand G H L (visible p)) z D
  puff : Puff h p q
  away : Outside L p q
  seeds : Raw L p → Raw L q
  len : q.length ≤ p.length + L.card
  size : ∀ T, vol T q ≤ vol T p + (L∩T).card
  last : ∀ d ≥ h, Capped d p → Capped d q

theorem Gated.end_higher (g : Gated S h b i t p q) (hd : h+1 ≤ d) (f : Capped d p) :
    Capped d q := by
  induction g with
  | nil => cases f
  | @pass t e p q ht g ih =>
    rcases f.head with ⟨rfl,k⟩|k
    · have l : bump S t e < b := by
        have z : ¬localAt S e := fun a => by have := a.1; omega
        simpa [bump,z] using ht
      generalize bump S t e = z at l g
      cases g with
      | nil => exact .last ((mute_bar hd _).mp k)
      | add => omega
    · exact .more (ih k)
  | add _ ih => exact .more (ih f)

theorem sizes {a c m : ℕ} (x : m ≤ a + (h+2)*b + c + (h+2)*c) :
    m ≤ a + (h+1+2)*(b+c) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at x ⊢
  omega

theorem join (f : Divide G H L) (hb : 0 < b) (start : Raw (H∪L) p)
    (hi : Shape G H h p q)
    (cross : Crossing G H L (h+1) q u)
    (gate : Gated (H∪L) h b i 0 u w)
    (lo : Shape G L h w z) :
    Shape G (H∪L) (h+1) p z := by
  have sep := f.apart
  refine ⟨?_,((hi.puff.weaken (Nat.le_succ _)).trans cross.puff).trans
    (gate.puff.trans (lo.puff.weaken (Nat.le_succ _))),?_,?_,?_,?_,?_⟩
  · obtain ⟨B,bh⟩ := hi.run
    obtain ⟨D,dh⟩ := lo.run
    rw [gate.clean] at dh
    exact ⟨_,bh.merge f Subset.rfl Subset.rfl (start.sub subset_union_left).noExit (cross.lift _ _ dh)⟩
  · intro T ht
    obtain ⟨x,y⟩ := Finset.disjoint_union_right.mp ht
    rw [lo.away T y,gate.real,cross.away T y,hi.away T x]
  · intro j hj
    rcases mem_union.mp hj with g|g
    · have n : Disjoint ({j} : Finset V) L := Finset.disjoint_singleton_left.mpr
        (fun k => disjoint_left.mp sep g k)
      rw [lo.away _ n,gate.real,cross.away _ n]
      exact hi.seen j g
    · exact lo.seen j g
  · have a := hi.len
    have b₁ := cross.len
    have c := gate.len hb
    have d := lo.len
    have g := cross.puff.trans (gate.puff.trans (lo.puff.weaken (Nat.le_succ _)))
    have j := Nat.mul_le_mul_left h (g.full H)
    have k := (gate.puff.trans (lo.puff.weaken (Nat.le_succ _))).full (H∪L)
    rw [vol_add sep,vol_add sep] at k
    rw [vol_add sep] at c
    rw [Finset.card_union_of_disjoint sep,vol_add sep]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at a d ⊢
    omega
  · intro T
    have a := hi.size T
    have b := cross.size T
    have c := gate.vol T
    have d := lo.size T
    rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint
        (sep.mono inter_subset_left inter_subset_left)]
    apply sizes
    omega
  · exact fun d hd he => lo.last d (Nat.le_of_succ_le hd)
      (gate.end_higher hd (cross.last d hd (hi.last d (Nat.le_of_succ_le hd) he)))

end WLMI.Flow
end

/-! # Reference trace for a leaf interval -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

variable {s : List V}

theorem choice (G : V → List V) (S A : Finset V) (i : V) :
    front G S A i = none ∨ ∃ j, front G S A i = some (ask j) := by
  cases he : front G S A i with
  | none => exact .inl rfl
  | some e =>
    have hh := (mem_send (List.mem_of_find?_eq_some he)).1
    exact .inr ⟨e.2,congrArg _ (Prod.ext hh rfl)⟩

theorem chosen (h : front G S A i = some (ask j)) : j ∈ S ∧ j ∈ A := by
  obtain ⟨_,_,_,_,_,f,g⟩ := front_some h
  exact ⟨f,g⟩

theorem Raw.tail (f : Raw S (e::p)) : Raw S p := fun _ a => f _ (List.mem_cons_of_mem _ a)

inductive Walk (G : V → List V) (S : Finset V) :
    Finset V → List V → List (Tok V) → List (Tok V) → Prop
  | done (A : Finset V) : Walk G S A [] [] []
  | pass {A : Finset V} {e : Tok V} {p q : List (Tok V)} (x : ¬localAt S e)
      (k : Walk G S A [] p q) : Walk G S A [] (e::p) (e::q)
  | old {A : Finset V} {i : V} {p q : List (Tok V)} (x : i ∈ S) (y : i ∉ A)
      (k : Walk G S A [] p q) : Walk G S A [] (ask i::p) (skip i::q)
  | fresh {A : Finset V} {i : V} {p q : List (Tok V)} (x : i ∈ S) (y : i ∈ A)
      (k : Walk G S (A.erase i) [i] p q) : Walk G S A [] (ask i::p) (enter i::q)
  | step {A : Finset V} {i j : V} {s : List V} {p q : List (Tok V)}
      (a : front G S A i = some (ask j)) (k : Walk G S (A.erase j) (j::i::s) p q) :
      Walk G S A (i::s) p (enter j::q)
  | exit {A : Finset V} {i : V} {s : List V} {p q : List (Tok V)}
      (a : front G S A i = none) (k : Walk G S A s p q) :
      Walk G S A (i::s) p (leave i::q)

theorem walk (G : V → List V) (S A : Finset V) (s : List V) (p : List (Tok V))
    (r : Raw S p) : ∃ q, Walk G S A s p q := by
  cases s with
  | nil =>
    cases p with
    | nil => exact ⟨_,.done _⟩
    | cons e p =>
      by_cases a : localAt S e
      · have he := r e List.mem_cons_self a
        obtain ⟨t,i⟩ := e
        dsimp only at he
        subst t
        by_cases hi : i ∈ A
        · obtain ⟨_,k⟩ := walk G S (A.erase i) [i] p r.tail
          exact ⟨_,.fresh a.2 hi k⟩
        · obtain ⟨_,k⟩ := walk G S A [] p r.tail
          exact ⟨_,.old a.2 hi k⟩
      · obtain ⟨_,k⟩ := walk G S A [] p r.tail
        exact ⟨_,.pass a k⟩
  | cons i s =>
    rcases choice G S A i with a|⟨j,a⟩
    · obtain ⟨_,k⟩ := walk G S A s p r
      exact ⟨_,.exit a k⟩
    · have := (chosen a).2
      obtain ⟨_,k⟩ := walk G S (A.erase j) (j::i::s) p r
      exact ⟨_,.step a k⟩
termination_by 2*(A.card+p.length)+s.length
decreasing_by
  all_goals subst_vars; simp only [length_cons,length_nil]
  all_goals first | omega | (have := Finset.card_erase_lt_of_mem (by assumption : _ ∈ A); omega)

def jobs (G : V → List V) (S : Finset V) (p : List (Tok V)) : List V → List (Tok V)
  | [] => visible p
  | i::s => send G S i ++ leave i :: jobs G S p s

theorem Walk.run (k : Walk G S A s p q) :
    ∃ B, Run G S A (jobs G S p s) (visible q) B := by
  induction k with
  | done => exact ⟨_,.nil _⟩
  | @pass A e p q x _ ih =>
    obtain ⟨B,j⟩ := ih
    rw [jobs,visible_cons,visible_cons]
    split
    · exact ⟨_,.pass (fun a => x ⟨by have := a.1; omega,a.2⟩) j⟩
    · exact ⟨_,j⟩
  | @old A i p q x y _ ih =>
    obtain ⟨_,j⟩ := ih
    rw [jobs,visible_cons,visible_cons,ite_eq_left (by simp [ask]),ite_eq_right (by simp [skip])]
    exact ⟨_,.past x y j⟩
  | @fresh A i p q x y _ ih =>
    obtain ⟨_,j⟩ := ih
    rw [jobs,visible_cons,visible_cons,ite_eq_left (by simp [ask]),ite_eq_left (by simp [enter])]
    exact ⟨_,.take x y (.pass (by simp [live,enter]) j)⟩
  | @step A i j s p q a _ ih =>
    obtain ⟨_,k⟩ := ih
    rw [jobs,visible_cons,ite_eq_left (by simp [enter])]
    exact ⟨_,(Run.lookup a Subset.rfl).mpr (.take (chosen a).1 (chosen a).2 (.pass (by simp [live,enter]) k))⟩
  | @exit A i s p q a _ ih =>
    obtain ⟨_,k⟩ := ih
    rw [jobs,visible_cons,ite_eq_left (by simp [leave])]
    exact ⟨_,(Run.remove (front_none a) (probing _ _ _)).mpr (.pass (by simp [live,leave]) k)⟩

theorem Walk.puff (k : Walk G S A s p q) : Puff 0 p q := by
  induction k with
  | done => exact Puff.refl _ _
  | pass _ _ ih => exact ih.same _
  | old _ _ _ ih => exact ih.more (by simp [ask,skip]; intro; omega) (by simp [localAt,ask,skip])
  | fresh _ _ _ ih => exact ih.more (by simp [ask,enter]; intro; omega) (by simp [localAt,ask,enter])
  | step _ _ ih => exact ih.extra (by simp [enter])
  | exit _ _ ih => exact ih.extra (by simp [leave])

theorem Walk.end_ok (k : Walk G S A s p q) (c : Capped d p) : Capped d q := by
  induction k with
  | done => cases c
  | pass _ z ih =>
    rcases c.head with ⟨rfl,g⟩|g
    · cases z; exact .last g
    · exact .more (ih g)
  | old _ _ _ ih | fresh _ _ _ ih =>
    rcases c.head with ⟨_,g⟩|g
    · simp [ask] at g
    · exact .more (ih g)
  | step _ _ ih | exit _ _ ih => exact .more (ih c)

theorem Walk.len (k : Walk G S A s p q) :
    q.length ≤ p.length + 2*A.card + s.length := by
  induction k with
  | done => simp
  | pass _ _ ih | old _ _ _ ih =>
    simp only [length_cons,length_nil] at ih ⊢; omega
  | fresh _ y _ ih =>
    have := card_erase_lt_of_mem y
    simp only [length_cons,length_nil] at ih ⊢; omega
  | exit _ _ ih => simp only [length_cons] at *; omega
  | @step A i j s p q a _ ih =>
    have hj := (chosen a).2
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
    simp only [length_cons,card_erase_of_mem hj] at ih ⊢; omega

end WLMI.Flow
end

/-! # Local size and first-entry invariants -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

variable {s : List V}

theorem card_step (T : Finset V) (hi : i ∈ A) :
    (A ∩ T).card = (A.erase i ∩ T).card + (if i ∈ T then 1 else 0) := by
  by_cases h : i ∈ T
  · have he : A.erase i ∩ T = (A ∩ T).erase i := by ext; simp
    rw [he,ite_eq_left h]
    exact (Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hi,h⟩)).symm
  · have he : A.erase i ∩ T = A ∩ T := by
      ext j
      by_cases f : j = i <;> simp [f,h]
    rw [he,ite_eq_right h,add_zero]

theorem Walk.size (k : Walk G S A s p q) (T : Finset V) :
    vol T q ≤ vol T p + 2 * (A∩T).card + vol T (s.map leave) := by
  induction k with
  | done => simp
  | pass _ _ ih => simp only [vol_cons] at *; omega
  | old _ _ _ ih =>
    simp only [vol_cons,localAt,ask,skip,show 3 < 4 by decide,show 0 < 4 by decide,true_and]
    omega
  | fresh _ y _ ih =>
    rw [card_step T y]
    simp only [List.map_cons,vol_cons,localAt,ask,enter,leave,show 0 < 4 by decide,
      show 1 < 4 by decide,show 2 < 4 by decide,true_and] at ih ⊢
    omega
  | step f _ ih =>
    rw [card_step T (chosen f).2]
    simp only [List.map_cons,vol_cons,localAt,enter,leave,
      show 1 < 4 by decide,show 2 < 4 by decide,true_and] at ih ⊢
    omega
  | exit _ _ ih =>
    rw [List.map_cons,vol_cons,vol_cons]
    omega

theorem Walk.away (k : Walk G S A s p q) (hs : ∀ i ∈ s, i ∈ S) : Outside S p q := by
  intro T hT
  induction k with
  | done => rfl
  | pass _ _ ih => rw [took_cons,took_cons,ih hs]
  | old x _ _ ih =>
    have hn := Finset.disjoint_left.mp hT.symm x
    simp [took_cons,localAt,skip,ask,hn,ih hs]
  | fresh x _ _ ih =>
    have hn := Finset.disjoint_left.mp hT.symm x
    simp [took_cons,localAt,enter,ask,hn,ih (by simpa using x)]
  | step a _ ih =>
    have hn := Finset.disjoint_left.mp hT.symm (chosen a).1
    have g := ih (by rw [List.forall_mem_cons]; exact ⟨(chosen a).1,hs⟩)
    simp [took_cons,localAt,enter,hn,g]
  | exit a _ ih =>
    have x := hs _ List.mem_cons_self
    have hn := Finset.disjoint_left.mp hT.symm x
    have g := ih fun _ u => hs _ (List.mem_cons_of_mem _ u)
    simp [took_cons,localAt,leave,hn,g]

theorem Witness.pass (k : Witness A p) (x : ¬localAt A e) : Witness A (e::p) := by
  intro j hj
  have h : ¬localAt {j} e := fun a => x ⟨a.1,(Finset.mem_singleton.mp a.2).symm ▸ hj⟩
  rw [took_cons,ite_eq_right h]
  exact k j hj

theorem Witness.start (k : Witness (A.erase i) p) : Witness A (enter i :: p) := by
  intro j hj
  by_cases g : j = i
  · subst j; simp [took_cons,localAt,enter]
  · simpa [took_cons,localAt,enter,Ne.symm g] using k j (mem_erase.mpr ⟨g,hj⟩)

theorem Walk.seen (k : Walk G S A s p q) (hs : ∀ i ∈ s, i ∉ A) (ha : A ⊆ S) :
    Witness A q := by
  induction k with
  | done => intro _ _; exact .inl rfl
  | pass x _ ih => exact (ih hs ha).pass (fun a => x ⟨a.1,ha a.2⟩)
  | old _ y _ ih => exact (ih hs ha).pass (fun a => y a.2)
  | fresh _ _ _ ih => exact (ih (by simp) ((Finset.erase_subset ..).trans ha)).start
  | step a _ ih =>
    refine (ih ?_ ((Finset.erase_subset ..).trans ha)).start
    rw [List.forall_mem_cons]
    exact ⟨Finset.notMem_erase _ _,fun i h e => hs i h (mem_erase.mp e).2⟩
  | exit _ _ ih =>
    exact (ih (fun i g => hs i (List.mem_cons_of_mem _ g)) ha).pass
      (fun a => hs _ List.mem_cons_self a.2)

theorem Walk.shape (k : Walk G S S [] p q) : Shape G S 0 p q :=
  ⟨k.run,k.puff,k.away (by simp),k.seen (by simp) Subset.rfl,
    by simpa using k.len, fun T => by simpa using k.size T,
    fun _ _ => k.end_ok⟩

end WLMI.Flow
end
