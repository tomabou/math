import GeneralMatching.Walk.Close

/-!
増加の開始時にはマッチングの各辺を両端の根で登録する。
登録のない根を始点とし、登録された根にはその辺を保持させる。
-/
namespace GM.Launch
open Finset WM Search Owner Alarm Visit Walk
noncomputable section
variable {F : Tree} {K : Cycles} {G : Network} {n m d i e : ℕ} {r : ℕ → ℕ}
  {l : Listing} {M : List ℕ} {b : Files} {t : Atlas} {y : ℕ → ℝ} {p q : Indices}
  {Y : Reals} {S : Nodes}

def endpoint (f : Triple → ℕ) (n : ℕ) (b : Files) (t : Atlas) (e : ℕ) :=
  (owner n t (f (Search.load n b e)),e)

def contacts (n : ℕ) (b : Files) (t : Atlas) (M : List ℕ) :=
  M.map (endpoint Prod.fst n b t) ++ M.map (endpoint (fun a => a.2.1) n b t)

def mates (n : ℕ) (b : Files) (t : Atlas) (M : List ℕ) :=
  Trie.table n (contacts n b t M)

def color (n : ℕ) (q : Indices) : Paint := fun i => (Trie.get n q i,none)

theorem contact_iff (a : Design F G K) (sm : Peel.Short n F.I) (data : Records n G b)
    (st : Stamped n F r t) (edges : OnEdges G.E M) :
    (i,e) ∈ contacts n b t M ↔ e ∈ M ∧ (upper F G.toEnds).atVertex e i := by
  have aux (f : Triple → ℕ) :
      (i,e) ∈ M.map (endpoint f n b t) ↔ e ∈ M ∧ owner n t (f (Search.load n b e)) = i := by
    simp [endpoint]
  rw [contacts,List.mem_append,aux,aux,←and_or_left]
  refine and_congr_right fun he => ?_
  obtain ⟨x,y⟩ := G.bounds _ (edges _ he)
  rw [←a.leaves] at x y
  rw [data.read (edges _ he)]
  simp only [info,st.owner sm x,st.owner sm y]
  rfl

theorem mates_ok (a : Design F G K) (sm : Peel.Short n F.I) (data : Records n G b)
    (st : Stamped n F r t) (edges : OnEdges G.E M)
    (sub : S ⊆ F.R) (pair : Pairs (upper F G.toEnds) M S) (hi : i ∈ F.R) :
    Trie.get n (mates n b t M) i = some e ↔
      e ∈ M ∧ (upper F G.toEnds).atVertex e i := by
  have eq := fun i e => contact_iff (i:=i) (e:=e) a sm data st edges
  have fit (v : ℕ × ℕ) (hv : v ∈ contacts n b t M) : v.1 < 2^n :=
    sm _ (F.roots (sub (pair.mem.mpr ⟨v.2,(eq _ _).mp hv⟩)))
  have present (j) (h : j ∈ M ∧ (upper F G.toEnds).atVertex j i) :
      Trie.get n (mates n b t M) i = some j := by
    refine Trie.table_eq fit ((eq _ _).mpr h) ?_
    rintro ⟨k,f⟩ hv (rfl : i = k)
    obtain ⟨hf,u⟩ := (eq _ _).mp hv
    exact pair.unique hf h.1 u h.2
  refine ⟨fun u => ?_, present e⟩
  by_cases w : i ∈ S
  · obtain ⟨j,hj,v⟩ := pair.mem.mp w
    obtain rfl := Option.some.inj (u.symm.trans (present j ⟨hj,v⟩))
    exact ⟨hj,v⟩
  have no : Trie.get n (mates n b t M) i = none := by
    apply table_absent fit (sm _ (F.roots hi))
    rintro ⟨k,f⟩ hv (rfl : k = i)
    exact w (pair.mem.mpr ⟨f,(eq _ _).mp hv⟩)
  rw [no] at u
  contradiction

theorem legal (a : Design F G K) (sm : Peel.Short n F.I) (data : Records n G b)
    (st : Stamped n F r t) (pairs : Search.Matching (board F G y) M d) :
    Legal (board F G y) (color n (mates n b t M)) d := by
  obtain ⟨S,sub,pair,edges,count⟩ := pairs
  have get := fun {i e} => mates_ok (i:=i) (e:=e) a sm data st
    (fun f hf => board_sub _ _ _ (edges f hf)) sub pair
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi e h
    obtain ⟨he,v⟩ := (get hi).mp (congrArg Prod.fst h)
    obtain ⟨j,jv⟩ := v.exists
    have hj := sub (pair.mem.mpr ⟨e,he,jv.right⟩)
    have ne : i ≠ j := by
      rintro rfl
      rcases jv with ⟨u,w⟩|⟨u,w⟩
      · exact pair.out he (u.trans w.symm)
      · exact pair.out he (w.trans u.symm)
    exact ⟨j,⟨hi,hj,ne,edges _ he,jv⟩,Prod.ext ((get hj).mpr ⟨he,jv.right⟩) rfl⟩
  · intro i _ e f h; simp [color,Search.fork] at h
  · intro i _ j h; simp [color,out] at h
  · intro P base _ i hi o
    exact base i hi (Prod.ext o rfl)
  have eq : free (board F G y) (color n (mates n b t M)) = F.R \ S := by
    ext i
    rw [mem_free,board_r,mem_sdiff]
    refine and_congr_right fun hi => ?_
    constructor
    · intro h his
      obtain ⟨e,he,v⟩ := pair.mem.mp his
      have w := (get hi).mpr ⟨he,v⟩
      simp [color,start,w] at h
    · intro no
      unfold color
      cases u : Trie.get n (mates n b t M) i with
      | none => rfl
      | some e => exact (no (pair.mem.mpr ⟨e,(get hi).mp u⟩)).elim
  rw [board_r] at sub count
  rw [eq,card_sdiff_of_subset sub]
  omega

end
end GM.Launch
