import GeneralMatching.Walk.CommitCode

/-! 実時刻の値からラベルと価格を登録し直す。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

abbrev Entry := ℕ × Card
abbrev Writes := List Entry
def applyAll (n : ℕ) (h : Cards) (L : Writes) := L.foldl (Trie.put n) h
def active (τ : ℝ) (q : Search.Label) (v b : ℝ) : Card :=
  (some q,v-speed τ (some q),b-speed τ (some q))
def silent (v : ℝ) : Card := (none,v,0)
def move (τ : ℝ) (q : Search.Label) (c : Card) : Card :=
  active τ q (Alarm.value τ c) (offset τ c)
def updated (F : Tree) (s : Paint) (n : ℕ) (h : Cards) (i : ℕ) :=
  if i ∈ F.R then label n h i else s i

structure WrittenAt (n : ℕ) (h : Cards) (L : Writes) (h' : Cards) : Prop where
  set : ∀ x ∈ L, Alarm.read n h' x.1 = x.2
  keep : ∀ i < 2^n, i ∉ L.map Prod.fst → Alarm.read n h' i = Alarm.read n h i

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}

variable {h h' : Cards} {rows : Writes} {q : Search.Label} {β : ℝ}

theorem applyAll_ok (sm : Trie.Fits n (rows.map Prod.fst)) (nd : (rows.map Prod.fst).Nodup) :
    WrittenAt n h rows (applyAll n h rows) := by
  induction rows generalizing h with
  | nil => exact ⟨by simp,fun _ _ _ => rfl⟩
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have key := sm x.1 List.mem_cons_self
    have p := ih (fun _ a => sm _ (List.mem_cons_of_mem _ a)) nd.2 (h:=Trie.put n h x)
    change WrittenAt _ _ _ (applyAll n (Trie.put n h x) l)
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|a
      · rw [p.keep _ key nd.1,Alarm.read,Trie.lookup,Trie.put,Trie.get_set_self]; rfl
      exact p.set _ a
    · intro i hi no
      rw [List.map_cons,List.mem_cons,not_or] at no
      rw [p.keep _ hi no.2,Alarm.read,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ key hi no.1]
      rfl

theorem active_old (p : Aligned n F s y τ g h) (hi : i ∈ F.R) :
    Alarm.read n h i = active τ (s i) (y i) (g i + stride s τ i) := by
  rw [p.root hi,active,speed_eq,add_sub_cancel_right]

theorem silent_old (p : Aligned n F s y τ g h) (hi : i ∈ F.I) (no : i ∉ F.R) :
    Alarm.read n h i = silent (y i) := by rw [p.data _ hi,description,if_neg no]; rfl

theorem updated_eq (p : Alarm.read n h' i = active τ q δ β)
    (hi : i ∈ H.R) : updated H s n h' i = q := by rw [updated,if_pos hi,label,p]; rfl

theorem updated_old (p : Aligned n F s y τ g h) (eq : Alarm.read n h' i = Alarm.read n h i)
    (hi : i ∈ F.R) (s' : Paint) (hj : i ∈ H.R) :
    updated H s' n h' i = s i ∧ intercept n h' i = g i := by
  rw [updated,if_pos hj,label,intercept,eq,p.root hi]
  exact ⟨rfl,rfl⟩

theorem shifted_eq (p : Alarm.read n h' i = active τ q δ β)
    (hi : i ∈ H.R) : intercept n h' i + stride (updated H s n h') τ i = β := by
  rw [intercept,p,active,←speed_eq,updated_eq p hi]
  exact sub_add_cancel .. 

theorem updated_ok (s : Paint) (root : ∀ i ∈ F.R,
      ∃ q b, Alarm.read n h' i = active τ q (y i) b)
    (below : ∀ i ∈ F.I, i ∉ F.R → Alarm.read n h' i = silent (y i))
    (off : ∀ i < 2^n, i ∉ F.I → (Alarm.read n h' i).1 = none) :
    Aligned n F (updated F s n h') y τ (intercept n h') h' := by
  refine ⟨?_,off⟩
  intro i hi
  rw [description]
  split
  · rename_i hr
    obtain ⟨q,b,val⟩ := root i hr
    rw [intercept,←speed_eq,updated_eq val hr,val]; rfl
  next no => exact below i hi no

end
end GM.Walk

