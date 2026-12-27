import GeneralMatching.Directed.Distances

/-!
価格差付きの成分併合。正流量の弧の向きは問わない。親への差を保持し、
固定回数の親参照後に成分の代表点までの差を得る。
-/
namespace GM.Offsets
open WM WM.BinaryNear.DSU GM.Directed
noncomputable section

abbrev Store := Table × Trie.T Weight
abbrev Entry := ℕ × Weight
def blank : Store := (.empty,.empty)
def delta (n : ℕ) (g : Store) (i : ℕ) := Trie.price n g.2 i

def ascend (n : ℕ) (g : Store) (z : Entry) : Entry :=
  (parent n g.1 z.1,z.2+delta n g z.1)
def locate (n : ℕ) (g : Store) (i : ℕ) := (ascend n g)^[n] (i,0)
def attach (n : ℕ) (g : Store) (u v : ℕ) (d : Weight) : Store :=
  (hook n g.1 u v,Trie.put n g.2 (v,d))

def unite (n : ℕ) (g : Store) (u v : Entry) (d : Weight) :=
  if decide (u.1 = v.1) then g else
  let w := d-u.2+v.2
  if decide (mass n g.1 v.1 ≤ mass n g.1 u.1)
  then attach n g u.1 v.1 (0-w)
  else attach n g v.1 u.1 w

def add (n : ℕ) (g : Store) (e : Arc) :=
  unite n g (locate n g (src e)) (locate n g (dst e)) (wt e)

def build (n : ℕ) (l : Arcs) := l.foldl (add n) blank

def difference (n : ℕ) (g : Store) (v q : ℕ) :=
  (locate n g v).2 - (locate n g q).2

structure Holds (n : ℕ) (g : Store) (s : ℕ → ℕ) (p : Price) : Prop where
  tracks : Tracks n g.1 s
  value : ∀ i < 2^n, delta n g i = p i - p (parent n g.1 i)

variable {n i u v : ℕ} {s : ℕ → ℕ} {g : Store} {p : Price}

theorem initial (n : ℕ) (p : Price) : Holds n blank id p := by
  refine ⟨Tracks.empty n,fun i _ => ?_⟩
  simp [delta,blank,Trie.price,Trie.lookup,parent,cell]

theorem Holds.walk (h : Holds n g s p) (hi : i < 2^n) (w : Weight) (a : ℕ) :
    (ascend n g)^[a] (i,w) =
      ((parent n g.1)^[a] i,w+p i-p ((parent n g.1)^[a] i)) := by
  induction a generalizing i w with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply,ascend,ih (h.tracks.points _ hi),Function.iterate_succ_apply,
      h.value i hi]
    congr 1
    abel

theorem Holds.at_vertex (h : Holds n g s p) (hi : i < 2^n) :
    locate n g i = (s i,p i-p (s i)) := by
  rw [locate,h.walk hi,zero_add]
  have eq : (parent n g.1)^[n] i = s i := (h.tracks.find hi).1
  rw [eq]

theorem Holds.join (h : Holds n g s p) (ru : Root n g.1 s u) (rv : Root n g.1 s v)
    (ne : u ≠ v) (hsize : mass n g.1 v ≤ mass n g.1 u) :
    Holds n (attach n g u v (p v - p u)) (WM.BinaryNear.DSU.join u v ∘ s) p := by
  refine ⟨h.tracks.attach ru rv ne hsize,?_⟩
  intro j hj
  have old := h.value _ hj
  simp only [attach,new_parent ru.valid rv.valid hj,delta,Trie.price,Trie.lookup,Trie.put,
    Trie.get_set _ _ _ rv.valid hj]
  by_cases isV : j=v
  · subst j
    simp [ne.symm]
  · rw [if_neg isV,if_neg isV]
    by_cases isU : j=u
    · subst j
      rw [if_pos rfl]
      rw [ru.parent] at old
      exact old
    · rw [if_neg isU]; exact old

theorem Holds.next (h : Holds n g s p) {e : Arc} (a : src e < 2^n) (b : dst e < 2^n)
    (eq : p (src e)-p (dst e)=wt e) :
    ∃ r, Holds n (add n g e) r p ∧ Fuses s r (s (src e)) (s (dst e)) := by
  have ru := (h.tracks.find a).2
  have rv := (h.tracks.find b).2
  have amount : wt e - (p (src e)-p (s (src e))) + (p (dst e)-p (s (dst e))) =
      p (s (src e)) - p (s (dst e)) := by rw [← eq]; abel
  simp only [add,h.at_vertex a,h.at_vertex b,unite,decide_eq_true_eq,amount]
  split
  · next eq =>
    exact ⟨s,h,.inl (by funext j; simp [WM.BinaryNear.DSU.join,eq])⟩
  · next ne =>
    split
    · next size =>
      rw [zero_sub,neg_sub]
      exact ⟨_,h.join ru rv ne size,.inl rfl⟩
    · next size =>
      exact ⟨_,h.join rv ru (Ne.symm ne) (le_of_not_ge size),.inr rfl⟩

theorem fold (h : Holds n g s p) {l : Arcs}
    (inside : ∀ e ∈ l, src e < 2^n ∧ dst e < 2^n)
    (eq : ∀ e ∈ l, p (src e)-p (dst e)=wt e) :
    ∃ r, Holds n (l.foldl (add n) g) r p ∧ (∀ i j, s i=s j → r i=r j) ∧
      ∀ e ∈ l, r (src e)=r (dst e) := by
  induction l generalizing g s with
  | nil => exact ⟨s,h,fun _ _ => id,by simp⟩
  | cons e l ih =>
    have bound := inside e List.mem_cons_self
    obtain ⟨r',ok,fused⟩ := h.next bound.1 bound.2 (eq _ List.mem_cons_self)
    obtain ⟨r,hr,kept,done⟩ := ih ok
      (fun _ he => inside _ (List.mem_cons_of_mem _ he))
      (fun _ he => eq _ (List.mem_cons_of_mem _ he))
    refine ⟨r,hr,fun _ _ he => kept _ _ (fused.equal he),fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact kept _ _ fused.connected
    · exact done _ hi

theorem recovers {q : ℕ} {l : Arcs} {x : Arc → ℕ} {use : Arc → Bool}
    (hq : q < 2^n) (inside : ∀ e ∈ l, src e < 2^n ∧ dst e < 2^n)
    (bal : Bal (supplies q) l x) (tight : TightOn l x p) (spec : ExtraOf l x use) :
    ∀ i < q, difference n (build n (l.filter use)) i q = normal p q i := by
  obtain ⟨s,h,_,done⟩ := fold (initial n p) (l:=l.filter use)
    (fun e he => inside _ (List.mem_filter.mp he).1)
    (fun e he => tight e (List.mem_filter.mp he).1
      ((spec _ (List.mem_filter.mp he).1).mp (List.mem_filter.mp he).2))
  have connected := propagate bal (fun i => s i = s q) rfl (fun e he hn eq =>
    (done _ (List.mem_filter.mpr ⟨he,(spec e he).mpr hn⟩)).trans eq)
  intro i hi
  rw [difference,build,h.at_vertex (hi.trans hq),h.at_vertex hq,connected i hi]
  simp [normal]

end
end GM.Offsets
