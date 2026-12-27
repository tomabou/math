import GeneralMatching.Alarm.Diary

/-! 全制約に対する下界と、選択された予約が実現する事象。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

inductive Event (F : Tree) (G : Network) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) : Notice → Prop
| expand {i} : i ∈ F.R → i ∈ F.branch → Inner s i → Event F G s y τ (expire y τ i)
| grow {i j e} : e ∈ G.E → (upper F G.toEnds).joins i e j → Outer s i → Far s j →
    Event F G s y τ (τ+margin F G y e,.inr e)
| meet {e} : e ∈ G.E → seen F s (G.a e) → seen F s (G.b e) → External F G.toEnds e →
    Event F G s y τ (τ+margin F G y e/2,.inr e)

def Stale (n : ℕ) (F : Tree) (G : Network) (q : Diary) (x : Notice) :=
  ∃ e ∈ G.E, x.2 = .inr e ∧ ¬ External F G.toEnds e ∧ Trie.get n q e = some x

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}

theorem Event.limit (h : Event F G s y τ x) : Limit F G y s (x.1-τ) := by
  cases h with
  | expand hi hb c =>
    simp only [expire,add_sub_cancel_left]; exact .expand hi hb c
  | grow he w a b =>
    simp only [add_sub_cancel_left]; exact .grow he w a b
  | meet he a b ne =>
    simp only [add_sub_cancel_left]; exact .meet he (.inl ⟨rfl,rfl⟩) a b ne

theorem Present.classify (h : Present n F G s a f q) (b : Booked n F s y τ g f m)
    (o : Offset F s y τ a g) (d : Design F G K) (eq : soon q m = some x) :
    Stale n F G q x ∨ Event F G s y τ x := by
  rcases best_mem eq with left|right
  · obtain ⟨e,he,val⟩ := h.built.mem left
    obtain ⟨mem,l,r,rfl⟩ := h.pair e he _ val
    by_cases ext : External F G.toEnds e
    · right; rw [duel,o.collision d mem l r ext]; exact .meet mem l r ext
    exact .inl ⟨_,mem,rfl,ext,val⟩
  · right
    obtain ⟨i,hi,val⟩ := b.built.mem right
    cases (b.root _ hi).mem val with
    | openAt hr hb c => exact .expand hr hb c
    | @reach u c _ far hu e sm =>
      subst i
      have no : ¬seen F s u := fun j => Outer.ne_far j far rfl
      obtain ⟨v,k,mem,w,l,rfl⟩ := h.leaf _ hu no _ sm
      simp only [visit,o.arrival d mem w l far]
      exact .grow mem (w.rename F.top) l far

theorem Covered.before (h : Covered n F G s a f q) (p : Present n F G s a f q)
    (b : Booked n F s y τ g f m) (o : Offset F s y τ a g)
    (d : Design F G K) (sm : Peel.Short n F.I) (lim : Limit F G y s δ) :
    AtMost (soon q m) (τ+δ) := by
  cases lim with
  | expand hi hb c =>
    exact b.soon (sm _ (F.roots hi)) (.openAt hi hb c)
  | grow he join a' l =>
    obtain ⟨v,u,w,rfl,rfl⟩ := orient join
    have no : ¬seen F s u := fun e => Outer.ne_far e l rfl
    obtain ⟨c,e,le⟩ := (h _ he).leaf _ _ w a' no
    have hu := (ends d he w).2
    have hi := Tree.index (F.leaves_sub hu)
    rw [←o.arrival d he w a' l]
    exact (b.soon (sm _ (F.roots hi)) (.reach hi l hu rfl e)).trans (sub_le_sub le le_rfl)
  | @meet e i j he w l r ne =>
    have ext : External F G.toEnds e := w.ne ne
    have both : seen F s (G.a e) ∧ seen F s (G.b e) := by
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨l,r⟩
      · exact ⟨r,l⟩
    rw [←o.collision d he both.1 both.2 ext]
    exact best_left (p.built.min ((h e he).pair both.1 both.2 ext))

theorem Covered.next (h : Covered n F G s a f q) (p : Present n F G s a f q)
    (b : Booked n F s y τ g f m) (o : Offset F s y τ a g)
    (sc : Scene F G K y s d) (sm : Peel.Short n F.I) (pos : 0 < d)
    (per : ∃ M, Spans G M) :
    ∃ x, soon q m = some x ∧ (Stale n F G q x ∨ Event F G s y τ x ∧ Safe F G y s (x.1-τ)) := by
  obtain ⟨_,sol⟩ := per
  obtain ⟨δ,a'⟩ := sc.exists_limit sol pos
  obtain ⟨x,eq,_⟩ := h.before p b o sc.toDesign sm a'
  refine ⟨x,eq,?_⟩
  rcases p.classify b o sc.toDesign eq with stale|good
  · exact .inl stale
  right
  refine ⟨good,safe (good.limit.nonneg sc.toSound) ?_⟩
  intro u hu
  have le := (h.before p b o sc.toDesign sm hu).le eq
  linarith

end
end GM.Alarm

