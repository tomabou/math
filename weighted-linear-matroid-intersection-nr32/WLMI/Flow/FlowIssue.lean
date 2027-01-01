import WLMI.Flow.FlowLeaf

/-! # Reference trace for a crossing, with a private set of issued requests -/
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

def releasing (H : Finset V) (e : Tok V) := e.1 = 2 ∧ e.2 ∈ H
instance : Decidable (releasing H e) := by unfold releasing; infer_instance

inductive Issue (G : V → List V) (H L : Finset V) :
    Finset V → List (Tok V) → List (Tok V) → Prop
  | nil (A : Finset V) : Issue G H L A [] []
  | pass {A : Finset V} {e : Tok V} {p q : List (Tok V)}
      (a : ¬releasing H e) (k : Issue G H L A p q) :
      Issue G H L A (e::p) (e::q)
  | close {A : Finset V} {i : V} {p q : List (Tok V)} (hi : i ∈ H)
      (a : front G L A i = none) (k : Issue G H L A p q) :
      Issue G H L A (leave i::p) (leave i::q)
  | give {A : Finset V} {i j : V} {p q : List (Tok V)} (hi : i ∈ H)
      (a : front G L A i = some (ask j)) (k : Issue G H L (A.erase j) (leave i::p) q) :
      Issue G H L A (leave i::p) (ask j::q)

theorem issue (G : V → List V) (H L A : Finset V) (p : List (Tok V)) :
    ∃ q, Issue G H L A p q := by
  cases p with
  | nil => exact ⟨_,.nil _⟩
  | cons e p =>
    by_cases g : releasing H e
    · obtain ⟨e,i⟩ := e
      have he : e = 2 := g.1
      subst e
      rcases choice G L A i with a|⟨j,a⟩
      · obtain ⟨_,k⟩ := issue G H L A p
        exact ⟨_,.close g.2 a k⟩
      · have h := card_erase_lt_of_mem (chosen a).2
        obtain ⟨_,k⟩ := issue G H L (A.erase j) (leave i :: p)
        exact ⟨_,.give g.2 a k⟩
    · obtain ⟨_,k⟩ := issue G H L A p
      exact ⟨_,.pass g k⟩
termination_by A.card+p.length
decreasing_by all_goals subst_vars; simp only [length_cons]; omega

theorem high_exit (hi : i ∈ H) :
    expand G H L (visible (leave i::p)) = send G L i ++ leave i :: expand G H L (visible p) := by
  simp [visible_cons,leave,expand,release,hi]

theorem Issue.lift (k : Issue G H L A p q) (hc : C ⊆ A) (g : Run G L C (visible q) z D) :
    Run G L C (expand G H L (visible p)) z D := by
  induction k generalizing C z with
  | nil => exact g
  | @pass A e p q a _ ih =>
    rw [visible_cons] at g ⊢
    split
    · next h =>
      rw [ite_eq_left h] at g
      obtain ⟨x,y,B,rfl,f,s⟩ := Run.split (p:=[e]) (q:=visible q) g
      unfold releasing at a
      rw [expand,List.flatMap_cons,release,ite_eq_right a]
      exact f.join (ih (f.sub.trans hc) s)
    · next h =>
      rw [ite_eq_right h] at g
      exact ih hc g
  | @close A i p q hi a _ ih =>
    rw [high_exit hi,Run.remove ((front_none a).down hc) (probing _ _ _)]
    rw [visible_cons,ite_eq_left (by simp [leave])] at g
    obtain ⟨x,y,B,rfl,f,s⟩ := Run.split (p:=[leave i]) (q:=visible q) g
    exact f.join (ih (f.sub.trans hc) s)
  | @give A i j p q hi a _ ih =>
    rw [high_exit hi,Run.lookup a hc]
    rw [visible_cons,ite_eq_left (by simp [ask])] at g
    obtain ⟨x,y,B,rfl,f,s⟩ := Run.split (p:=[ask j]) (q:=visible q) g
    have d : B ⊆ A.erase j :=
      fun k e => mem_erase.mpr ⟨fun w => f.used (chosen a).1 (w ▸ e), hc (f.sub e)⟩
    rw [← high_exit hi]
    exact f.join (ih d s)

theorem Issue.puff (k : Issue G H L A p q) (h : ℕ) : Puff h p q := by
  induction k with
  | nil => exact Puff.refl _ _
  | pass _ _ ih | close _ _ _ ih => exact ih.same _
  | give _ _ _ ih => exact ih.extra (by simp [ask])

theorem Issue.away (k : Issue G H L A p q) : Outside L p q := by
  intro T hT
  induction k with
  | nil => rfl
  | pass _ _ ih | close _ _ _ ih => rw [took_cons,took_cons,ih]
  | give _ a _ ih =>
    have hn := Finset.disjoint_left.mp hT.symm (chosen a).1
    simp [took_cons,localAt,ask,hn,ih]

theorem Issue.seeds (k : Issue G H L A p q) (r : Raw L p) : Raw L q := by
  induction k with
  | nil => exact r
  | pass _ _ ih | close _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|g
    · exact r _ List.mem_cons_self
    · exact ih r.tail e g
  | give _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|g
    · exact fun _ => rfl
    · exact ih r e g

theorem Issue.len (k : Issue G H L A p q) : q.length ≤ p.length + A.card := by
  induction k with
  | nil => simp
  | pass _ _ ih | close _ _ _ ih => simp only [length_cons]; omega
  | give _ a _ ih =>
    have := card_erase_lt_of_mem (chosen a).2
    rw [length_cons]
    omega

theorem Issue.size (k : Issue G H L A p q) (T : Finset V) :
    vol T q ≤ vol T p + (A ∩ T).card := by
  induction k with
  | nil => simp
  | pass _ _ ih | close _ _ _ ih => rw [vol_cons,vol_cons]; omega
  | give _ a _ ih =>
    rw [card_step T (chosen a).2,vol_cons]
    simp only [localAt,ask,show 0 < 4 by decide,true_and]; omega

theorem Issue.end_ok (k : Issue G H L A p q) (c : Capped d p) : Capped d q := by
  induction k with
  | nil => cases c
  | pass _ z ih =>
    rcases c.head with ⟨rfl,g⟩|g
    · cases z; exact .last g
    · exact .more (ih g)
  | close _ _ z ih =>
    rcases c.head with ⟨_,g⟩|g
    · simp only [leave] at g; omega
    · exact .more (ih g)
  | give _ _ _ ih => exact .more (ih c)

theorem Issue.shape (k : Issue G H L L p q) (h : ℕ) : Crossing G H L h p q :=
  ⟨fun _ _ => k.lift Subset.rfl,k.puff h,k.away,k.seeds,k.len,k.size,fun _ _ => k.end_ok⟩

end WLMI.Flow
