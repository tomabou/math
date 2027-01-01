import GeneralMatching.Peeling.Degree

/-! 入射表。同じ原辺番号を両端の次数・番号和に反映する。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}
open WM
open WM.Near.Peel (Rows blank flag change read write no_mark)

abbrev Board := Rows × Trie.T Item
def zero : Board := (blank,.empty)

def changeAt (add : Bool) (n : ℕ) (r : Rows) (i e : ℕ) :=
  write n r i (change add (read n r i) e)
def edit (add : Bool) (n : ℕ) (s : Board) (p : Item) : Board :=
  (changeAt add n (changeAt add n s.1 p.2.1 p.1) p.2.2 p.1,
   Trie.set Trie.first n s.2 p.1 (if add then some p else none))

def load (n : ℕ) (l : List Item) := l.foldr (fun p s => edit true n s p) zero
def entry (n : ℕ) (s : Board) (e : ℕ) := Trie.lookup n s.2 e (0,0,0)
def other (p : Item) (i : ℕ) := p.2.1+p.2.2-i

theorem other_eq (h : g.joins i e j) : other (row g e) i = j := by
  unfold other row
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega

structure Fit (g : Ends) (n : ℕ) (E : Nodes) : Prop where
  clean : Loopless g E
  vertices : Short n (seen g E)
  numbers : Short n E

structure Stored (g : Ends) (n : ℕ) (E : Nodes) (s : Board) : Prop extends Fit g n E where
  live : Trie.Built Trie.first n s.2
  ready : Trie.Built Trie.first n s.1.2
  items : ∀ i < 2^n, Trie.get n s.2 i = if i ∈ E then some (row g i) else none
  data : ∀ i < 2^n, read n s.1 i = stat g E i
  leaf : ∀ i < 2^n, Trie.get n s.1.2 i = flag i (stat g E i)

variable {s : Board} {r : Rows} {p : Item} {add : Bool}

theorem Fit.sub (h : Fit g n E) (sub : S ⊆ E) : Fit g n S :=
  ⟨fun _ he => h.clean _ (sub he),fun _ hi => h.vertices _ (sub_seen sub hi),
    fun _ he => h.numbers _ (sub he)⟩

theorem stored_zero (g : Ends) (n : ℕ) : Stored g n ∅ zero := by
  refine ⟨⟨by simp [Loopless],by simp [Short,seen],by simp [Short]⟩,
    Trie.built_empty rfl _,Trie.built_empty rfl _,?_,?_,?_⟩ <;>
    simp [zero,blank,WM.Near.Peel.read,Trie.lookup,stat,deg,incident,flag]

theorem at_eq (add : Bool) (n : ℕ) (r : Rows) (i e : ℕ) :
    read n (changeAt add n r i e) i = change add (read n r i) e ∧
    Trie.get n (changeAt add n r i e).2 i = flag i (change add (read n r i) e) := by
  simp [changeAt,WM.Near.Peel.read,write,Trie.lookup,Trie.put]

theorem at_ne (add : Bool) (r : Rows) (e : ℕ) (hi : i < 2^n) (hj : j < 2^n) (ne : j ≠ i) :
    read n (changeAt add n r i e) j = read n r j ∧
    Trie.get n (changeAt add n r i e).2 j = Trie.get n r.2 j := by
  simp only [changeAt,WM.Near.Peel.read,write,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ hi hj ne,and_self]

theorem stat_change (hin : e ∉ E) (hm : g.atVertex e i) :
    stat g (insert e E) i = change true (stat g E i) e ∧
    stat g E i = change false (stat g (insert e E) i) e := by
  have hn : e ∉ incident g E i := fun h => hin (mem_inc.mp h).1
  unfold Ends.atVertex at hm
  simp only [stat,deg,inc_insert,if_pos hm,card_insert_of_notMem hn,sum_insert hn,change,
    if_true,Bool.false_eq_true,if_false]
  exact ⟨Prod.ext rfl (add_comm ..),Prod.ext (by simp) (by simp)⟩

theorem Stored.edit_ok (h : Stored g n E s) (ft : Fit g n T)
    (small : i < 2^n) (left : g.a i < 2^n) (right : g.b i < 2^n) (ne : g.out i)
    (mem : i ∈ T ↔ add = true)
    (same : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ E))
    (stats : ∀ j, g.atVertex i j → stat g T j = change add (stat g E j) i) :
    Stored g n T (edit add n s (row g i)) := by
  have both (j : ℕ) (hj : j < 2^n) :
      read n (edit add n s (row g i)).1 j = stat g T j ∧
      Trie.get n (edit add n s (row g i)).1.2 j = flag j (stat g T j) := by
    simp only [edit,row]
    by_cases hb : j = g.b i
    · subst j
      rw [(at_eq ..).1,(at_eq ..).2,(at_ne _ _ _ left right (Ne.symm ne)).1,
        h.data _ right,stats _ (.inr rfl)]
      exact ⟨rfl,rfl⟩
    rw [(at_ne _ _ _ right hj hb).1,(at_ne _ _ _ right hj hb).2]
    by_cases ha : j = g.a i
    · subst j
      rw [(at_eq ..).1,(at_eq ..).2,h.data _ left,stats _ (.inl rfl)]
      exact ⟨rfl,rfl⟩
    have eq : incident g T j = incident g E j := by
      ext e
      by_cases he : e=i
      · subst e
        simp [mem_inc,Ends.atVertex,Ne.symm ha,Ne.symm hb]
      rw [mem_inc,mem_inc,same _ he]
    rw [(at_ne _ _ _ left hj ha).1,(at_ne _ _ _ left hj ha).2,h.data _ hj,h.leaf _ hj]
    simp only [stat,deg,eq,and_self]
  refine ⟨ft,h.live.set _ _,(h.ready.set _ _).set _ _,?_,
    fun _ hj => (both _ hj).1,fun _ hj => (both _ hj).2⟩
  intro j hj
  simp only [edit,row,Trie.get_set _ _ _ small hj]
  by_cases eq : j = i
  · subst j; simp [mem]
  simp only [if_neg eq,h.items _ hj,same _ eq,row]

theorem Stored.remove (h : Stored g n E s) (he : e ∈ E) :
    Stored g n (E.erase e) (edit false n s (row g e)) := by
  refine h.edit_ok (h.toFit.sub (erase_subset ..)) (h.numbers _ he)
    (h.vertices _ (seen_left he)) (h.vertices _ (seen_right he)) (h.clean _ he)
    (by simp) (fun j hj => by simp [hj]) ?_
  intro j hq
  have eq := (stat_change (notMem_erase e E) hq).2
  rwa [insert_erase he] at eq

theorem stored_load {w : List Item} (h : Fit g n E) (c : Catalog E (row g) w) :
    Stored g n E (load n w) := by
  obtain ⟨a,nd,rfl,rfl⟩ := c.order
  clear c
  induction a with
  | nil => exact stored_zero g n
  | cons e a ih =>
    rw [List.toFinset_cons] at *
    obtain ⟨hn,tail⟩ := List.nodup_cons.mp nd
    have sub := h.sub (subset_insert ..)
    have he := mem_insert_self e a.toFinset
    exact (ih tail sub).edit_ok h (h.numbers _ he) (h.vertices _ (seen_left he))
      (h.vertices _ (seen_right he)) (h.clean _ he) (by simp)
      (fun _ hj => by simp [hj])
      (fun _ ht => (stat_change (show e ∉ a.toFinset by simpa using hn) ht).1)

theorem Stored.get (h : Stored g n E s) (he : e ∈ E) : entry n s e = row g e := by
  rw [entry,Trie.lookup,h.items _ (h.numbers _ he),if_pos he]; rfl

theorem Stored.any (h : Stored g n E s) (hs : Trie.summary s.2 = some p) :
    ∃ e ∈ E, p = row g e := by
  obtain ⟨i,hi,eq⟩ := h.live.mem (fun x y => by cases x <;> simp [Trie.first]) hs
  rw [h.items _ hi] at eq
  split at eq
  · exact ⟨i,‹_›,(Option.some.inj eq).symm⟩
  · contradiction

theorem all_none {α : Type} {t : Trie.T α} (h : Trie.Built Trie.first n t)
    (hh : Trie.summary t = none) (u : ℕ) : Trie.get n t u = none := by
  induction n generalizing t u with
  | zero => exact hh
  | succ n ih =>
    rw [Trie.Built] at h
    rw [h.1,Trie.first] at hh
    cases he : Trie.summary (Trie.left t) with
    | none =>
      rw [he] at hh
      rw [Trie.get]; split
      · exact ih h.2.1 he _
      · exact ih h.2.2 hh _
    | some a => simp [he] at hh

theorem Stored.empty (h : Stored g n E s) (hs : Trie.summary s.2 = none) : E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have eq := h.items e (h.numbers _ he)
  rw [all_none h.live hs,if_pos he] at eq
  contradiction

theorem Stored.tip (h : Stored g n E s) (hs : Trie.summary s.1.2 = some (i,e)) :
    e ∈ E ∧ g.atVertex e i ∧ i ∉ seen g (E.erase e) := by
  obtain ⟨v,hv,eq⟩ := h.ready.mem (fun x y => by cases x <;> simp [Trie.first]) hs
  rw [h.leaf _ hv,flag] at eq
  split at eq
  · next hx =>
    obtain ⟨a,he,ha,sum,hv⟩ := degree_one (show deg g E v = 1 from of_decide_eq_true hx)
    rw [sum] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨he,ha,hv⟩
  · contradiction

theorem Stored.stalled (h : Stored g n E s) (hs : Trie.summary s.1.2 = none) :
    ∀ i ∈ seen g E, deg g E i ≠ 1 := by
  intro i hi eq
  have a := h.leaf i (h.vertices i hi)
  rw [no_mark h.ready hs] at a
  simp [flag,stat,eq] at a

end
end GM.Peel
