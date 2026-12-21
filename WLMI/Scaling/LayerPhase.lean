import WLMI.Scaling.LayerRun

/-! # Canonical choices and the height bands for one depth-first pass -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {L d : ℕ}

def priority {m : ℕ} (h : Height m) (i : Fin m) := toLex (h i,i)

def first {m : ℕ} (h : Height m) (P : Fin m → Prop) : Option (Fin m) := by
  classical
  let s := univ.filter P
  exact if hs : s.Nonempty then some (s.exists_max_image (priority h) hs).choose else none

theorem first_some {m : ℕ} {h : Height m} {P : Fin m → Prop} {i : Fin m}
    (hi : first h P = some i) : P i ∧ ∀ j, P j → priority h j ≤ priority h i := by
  classical
  dsimp only [first] at hi
  split at hi
  · rename_i hn
    cases hi
    obtain ⟨ha,hb⟩ := (Finset.exists_max_image _ (priority h) hn).choose_spec
    exact ⟨(mem_filter.mp ha).2,fun j hj => hb j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩
  · contradiction

theorem first_none {m : ℕ} {h : Height m} {P : Fin m → Prop}
    (hi : first h P = none) : ∀ j, ¬ P j := by
  classical
  dsimp only [first] at hi
  split at hi
  · contradiction
  · rename_i hn
    exact fun j hj => hn ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩

theorem winner {m : ℕ} {h : Height m} {P : Fin m → Prop} {i : Fin m}
    (hi : first h (fun j => P j ∧ L ≤ h j) = some i) :
    P i ∧ L ≤ h i ∧ ∀ j, P j → h j ≤ h i := by
  obtain ⟨⟨hp,hg⟩,hm⟩ := first_some hi
  refine ⟨hp,hg,fun j hj => ?_⟩
  rcases lt_or_ge (h j) L with h'|h'
  · exact h'.le.trans hg
  · exact (Prod.Lex.le_iff.mp (hm j ⟨hj,h'⟩)).elim le_of_lt (fun h => h.1.le)

theorem exhausted {m : ℕ} {h : Height m} {P : Fin m → Prop}
    (hi : first h (fun j => P j ∧ L ≤ h j) = none) (hh : apart d L h) :
    ∀ j, P j → h j < d :=
  fun j hj => (hh j).resolve_right (fun hg => first_none hi j ⟨hj,hg⟩)

theorem apart.inc {m : ℕ} {h : Height m} (hh : apart d L h) : apart (d+1) L h :=
  fun j => (hh j).imp (fun hx => Nat.lt_succ_of_lt hx) id

omit [Field K] in
theorem Band.stopCol (h : Band S a b c d L) (e : Fin n) :
    Band S a b (update c e d) (d+1) L :=
  ⟨h.src.inc,h.dst.inc,h.col.inc.set _ (.inl (Nat.lt_succ_self _)),h.sink⟩

omit [Field K] in
theorem Band.stopRow (h : Band S a b c d L) (i : Fin r) :
    Band S (update a i d) (dropB S b i d) c (d+1) L := by
  refine ⟨h.src.inc.set _ (.inl (Nat.lt_succ_self _)),?_,h.col.inc,?_⟩
  · intro j
    unfold dropB
    split
    · exact h.dst.inc j
    split
    · exact .inl (Nat.lt_succ_self _)
    · exact h.dst.inc j
  · intro j hj
    cases hi : S.1.2 i <;> simpa [dropB,hi,hj] using h.sink j hj

def root (L : ℕ) (S : Pair K r n) (a : Height r) :=
  first a fun i => S.1.2 i = none ∧ L ≤ a i

def chooseL (L : ℕ) (S : Pair K r n) (x : Wt r) (p : Wt n) (c : Height n) (i : Fin r) :=
  first c fun e => Left S x p i e ∧ L ≤ c e

def chooseR (L : ℕ) (S : Pair K r n) (y : Wt r) (q : Wt n) (b : Height r) (e : Fin n) :=
  first b fun j => Right S y q j e ∧ L ≤ b j

theorem best (ha : chooseL L S x p c i = some e) (hb : chooseR L S y q b e = some j) :
    BestArc S x y b c p q i j e ∧ L ≤ b j := by
  obtain ⟨hi,_,hi'⟩ := winner (P := Left S x p i) ha
  obtain ⟨hj,hl,hj'⟩ := winner (P := fun k => Right S y q k e) hb
  exact ⟨⟨hi,hj,fun {g} h => hi' g h,fun {k} h => hj' k h⟩,hl⟩

end WLMI.Layer
end

/-! # The exact transition of a blocking search -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {L d : ℕ} {st : Stack r n}

abbrev Mode (r n : ℕ) := Option (Fin r × Stack r n)
abbrev Work (K : Type) (r n : ℕ) := Frame K r n × ℕ × Mode r n

def resumeAt (st : Stack r n) : Mode r n :=
  match st with
  | [] => none
  | t::ts => some (t.1,ts)

def visit (L T : ℕ) (p q : Wt n) (S : Pair K r n) (x y : Wt r)
    (a b : Height r) (c : Height n) (d : ℕ) (i : Fin r) (st : Stack r n) : Work K r n :=
  match chooseL L S x p c i with
  | none => ((S,(x,y),update a i d,dropB S b i d,c),d+1,resumeAt st)
  | some e =>
    match chooseR L S y q b e with
    | none => ((S,(x,y),a,b,update c e d),d+1,some (i,st))
    | some j =>
      match S.2.2 j with
      | none => (rewind T ((i,j,e)::st) (S,(x,y),a,b,c),d,none)
      | some f =>
        ((S,(x,y),a,b,c),d,some ((locate S.1.2 f).getD i,(i,j,e)::st))

def advance (L T : ℕ) (p q : Wt n) (z : Work K r n) :
    Work K r n ⊕ Frame K r n :=
  let S := z.1.1
  let a := z.1.2.2.1
  match z.2.2 with
  | none =>
    match root L S a with
    | none => .inr z.1
    | some i => .inl (z.1,z.2.1,some (i,[]))
  | some (i,st) =>
    .inl (visit L T p q S z.1.2.1.1 z.1.2.1.2 a z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 i st)

def depth {r n : ℕ} : Mode r n → ℕ
  | none => 0
  | some (_,st) => st.length+1

def live (L : ℕ) (a : Height r) (c : Height n) := alive L a + alive L c

def remaining (L : ℕ) (z : Work K r n) :=
  2*live L z.1.2.2.1 z.1.2.2.2.2 - depth z.2.2

theorem live_le (L : ℕ) (a : Height r) (c : Height n) : live L a c ≤ r+n := by
  unfold live alive
  exact Nat.add_le_add (card_le_univ _ |>.trans (by simp)) (card_le_univ _ |>.trans (by simp))

theorem Prefix.height (s : Prefix S x y b c p q i st)
    (h : Good S x y a b c p q T) (hi : L ≤ a i) :
    st.length + 1 ≤ alive L a := by
  suffices st.length + 1 ≤ #(univ.filter fun u => a i ≤ a u) from
    this.trans (card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ u,hi.trans (mem_filter.mp hu).2⟩))
  induction s with
  | root hx => simp only [List.length_nil,zero_add]; exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  | @push u j g v e st hm z _ ih =>
    obtain ⟨h₁,h₂⟩ := h.higher hm z
    have h₃ := h₁.trans h₂
    have h₄ := ih (hi.trans h₃.le)
    rw [List.length_cons]
    apply Nat.lt_of_le_of_lt h₄
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i,h₃.le.trans (mem_filter.mp hi).2⟩,?_⟩
    intro hs
    exact h₃.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ u,le_rfl⟩))).2

def Ready (S : Pair K r n) (x y : Wt r) (a b : Height r) (c : Height n)
    (p q : Wt n) (L : ℕ) : Mode r n → Prop
  | none => True
  | some (i,st) => Prefix S x y b c p q i st ∧ L ≤ a i

variable {m : Mode r n}

theorem Prefix.pop (s : Prefix S x y b c p q i st) (h : Good S x y a b c p q T)
    (hd : d < L) (hi : L ≤ a i) :
    Ready S x y (update a i d) (dropB S b i d) c p q L (resumeAt st) := by
  cases s with
  | root => exact True.intro
  | @push _ j g u e ts hm z pre =>
    obtain ⟨h₁,h₂⟩ := h.higher hm z
    have hne : u ≠ i := by rintro rfl; omega
    exact ⟨pre.lower h (cut := a i + 1) (by omega)
      (h.dropB_le (hd.le.trans hi)) (fun _ => ⟨le_rfl,fun _ => rfl⟩),
      by rw [update_of_ne hne]; omega⟩

theorem Prefix.miss (s : Prefix S x y b c p q i st) (h : Good S x y a b c p q T)
    (hd : d < L) (hi : L ≤ c e) (he : Left S x p i e) :
    Prefix S x y b (update c e d) p q i st := by
  apply s.lower h (cut := a i) le_rfl (fun _ => ⟨le_rfl,fun _ => rfl⟩)
  intro f
  have := h.lt he
  by_cases hf : f = e
  · subst f; simp; omega
  · simp [hf]

theorem depth_pop (st : Stack r n) : depth (resumeAt st) = st.length := by
  cases st <;> rfl

end WLMI.Layer
end

/-! # What a sequence of completed stack traversals preserves -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Fast Gauss

/-- Keeping the original unused unit columns is needed for the upper
bound on the sum of prices. The unused slots need not have equal prices. -/
structure Transfer (S : Pair K r n) (y : Wt r) (S' : Pair K r n) (y' : Wt r) (k : ℕ) :
    Prop where
  left : Net S.1.1 S'.1 (fun u => S.1.2 u = none)
  right : Net S.2.1 S'.2 (fun v => S.2.2 v = none ∧ y' v = y v)
  price : score y' = score y + k
  card : (picked S.1.2).card ≤ (picked S'.1.2).card
  same : (picked S.1.2).card = (picked S'.1.2).card → S' = S ∧ y' = y ∧ k = 0

variable {S' S'' : Pair K r n} {y' y'' : Wt r} {k m L d : ℕ} {z : Frame K r n}

theorem net_self {s : Side K r n} {P : Fin r → Prop}
    (h : ∀ i, s.2 i = none → P i) : Net s.1 s P :=
  ⟨1,Matrix.one_mul _,fun i hi => ⟨h i hi,fun _ => Matrix.one_apply⟩⟩

theorem net_trans {A : Tab K r n} {s t : Side K r n} {P Q R : Fin r → Prop}
    (h : Net A s P) (g : Net s.1 t Q)
    (hq : ∀ i, Q i → s.2 i = none) (hr : ∀ i, P i → Q i → R i) : Net A t R := by
  obtain ⟨M,hm,hu⟩ := h
  obtain ⟨N,hn,hv⟩ := g
  refine ⟨N*M,by rw [Matrix.mul_assoc,hm,hn],?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := hv i hi
  obtain ⟨h₃,h₄⟩ := hu i (hq i h₁)
  exact ⟨hr _ h₃ h₁,fun j => (h₄.mul N j).trans (h₂ j)⟩

theorem Transfer.refl (S : Pair K r n) (y : Wt r) : Transfer S y S y 0 :=
  ⟨net_self (fun _ h => h),net_self (fun _ h => ⟨h,rfl⟩),by simp,le_rfl,
    fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem Transfer.trans (h : Transfer S y S' y' k) (g : Transfer S' y' S'' y'' m) :
    Transfer S y S'' y'' (k+m) := by
  refine ⟨net_trans h.left g.left (fun _ h => h) (fun _ h _ => h),
    net_trans h.right g.right (fun _ h => h.1) (fun _ h g => ⟨h.1,g.2.trans h.2⟩),
    by rw [g.price,h.price,add_assoc,Nat.cast_add],h.card.trans g.card,?_⟩
  intro he
  obtain ⟨hs,hy,hk⟩ := h.same (le_antisymm h.card (g.card.trans he.ge))
  obtain ⟨hs',hy',hm⟩ := g.same (le_antisymm g.card (he.ge.trans h.card))
  exact ⟨hs'.trans hs,hy'.trans hy,by omega⟩

theorem Effect.transfer (h : Effect D F S x y a c p q T d L j k z) :
    Transfer S y z.1 z.2.1.2 k := by
  obtain ⟨M,hM,hu⟩ := h.right
  exact ⟨h.left,⟨M,hM,fun i hi => ⟨(hu i hi).1.2,(hu i hi).2⟩⟩,
    h.price,by rw [h.card]; omega,fun he => by have := h.card; omega⟩

/-- The numeric counter equals the number of actual labels inserted by
the rewinds. The traversal itself does not need to store this counter. -/
def inserted (w : Work K r n) (L : ℕ) (p q : Wt n) : ℕ :=
  match w.2.2 with
  | none => 0
  | some (i,st) =>
    let z := w.1
    match chooseL L z.1 z.2.1.1 p z.2.2.2.2 i with
    | none => 0
    | some f =>
      match chooseR L z.1 z.2.1.2 q z.2.2.2.1 f with
      | none => 0
      | some j => if z.1.2.2 j = none then st.length+1 else 0

end WLMI.Layer
end

/-! # Every DFS transition strictly decreases a linear potential -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {L d : ℕ} {st : Stack r n}

structure Running (D F : Tab K r n) (p q : Wt n) (L T : ℕ) (z : Work K r n) : Prop where
  valid : Valid D F z.1.1
  good : Good z.1.1 z.1.2.1.1 z.1.2.1.2 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 p q T
  band : Band z.1.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 L
  pos : 0 < z.2.1
  room : z.2.1 + live L z.1.2.2.1 z.1.2.2.2.2 ≤ L
  top : L ≤ T
  ready : Ready z.1.1 z.1.2.1.1 z.1.2.1.2 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 p q L z.2.2

structure Progress (D F : Tab K r n) (p q : Wt n) (L T : ℕ) (z z' : Work K r n) : Prop where
  run : Running D F p q L T z'
  less : remaining L z' < remaining L z
  keep : z'.1.2.1.1 = z.1.2.1.1
  gain : Transfer z.1.1 z.1.2.1.2 z'.1.1 z'.1.2.1.2 (inserted z L p q)

variable {z z' : Work K r n}

theorem visiting (h : Running D F p q L T ((S,(x,y),a,b,c),d,some (i,st))) :
    Progress D F p q L T ((S,(x,y),a,b,c),d,some (i,st))
      (visit L T p q S x y a b c d i st) := by
  rcases h with ⟨hv,hg,hb,hp,hm,ht,hs⟩
  dsimp only [Ready] at hs
  dsimp only at hv hg hb hp hm
  obtain ⟨sp,hi⟩ := hs
  have hn := sp.height hg hi
  unfold live at hm
  have hd : d < L := by omega
  have hl : 0 < L := by omega
  unfold visit
  cases hc : chooseL L S x p c i with
  | none =>
    have he := exhausted (P := Left S x p i) hc hb.col
    have h₁ := retire hi hd
    refine ⟨⟨hv,hg.stopRow hv hp (hd.le.trans hi) he,hb.stopRow i,by simp,
      ?_,ht,sp.pop hg hd hi⟩,?_,rfl,?_⟩
    · dsimp only [live]; omega
    · dsimp only [remaining,live]; rw [depth_pop]; dsimp only [depth]; omega
    · simpa only [inserted,hc] using Transfer.refl S y
  | some f =>
    obtain ⟨hf,hlf,_⟩ := winner (P := Left S x p i) hc
    dsimp only
    cases hr : chooseR L S y q b f with
    | none =>
      have he := exhausted (P := fun k => Right S y q k f) hr hb.dst
      have h₁ := retire hlf hd
      refine ⟨⟨hv,hg.stopCol hp (hd.le.trans hlf) he,hb.stopCol f,by simp,
        ?_,ht,sp.miss hg hd hlf hf,hi⟩,?_,rfl,?_⟩
      · dsimp only [live]; omega
      · dsimp only [remaining,live,depth]; omega
      · simpa only [inserted,hc,hr] using Transfer.refl S y
    | some j =>
      obtain ⟨hz,hj⟩ := best hc hr
      dsimp only
      cases hk : S.2.2 j with
      | none =>
        have he := rewind_ok hv hg hb hp hl ht sp hz hk
        refine ⟨⟨he.valid,he.ordered,he.band,hp,?_,ht,True.intro⟩,?_,he.keep,?_⟩
        · dsimp only [live]
          rw [he.source]
          have := he.labels
          omega
        · dsimp only [remaining,live,depth]
          rw [he.source]
          have := he.labels
          omega
        · simpa only [inserted,hc,hr,hk,ite_true] using he.transfer
      | some g =>
        obtain ⟨u,hu⟩ := hv.back hk
        have hm' : Matched S u j g := ⟨hu,hk⟩
        have ht' := (hg.pair hm').2.2.1
        simp only [locate_ok hv.ba hu,Option.getD_some]
        refine ⟨⟨hv,hg,hb,hp,hm,ht,Prefix.push hm' hz sp,hj.trans ht'.ge⟩,?_,rfl,?_⟩
        · dsimp only [remaining,live,depth,List.length_cons]
          omega
        · simpa only [inserted,hc,hr,hk,reduceCtorEq,ite_false] using Transfer.refl S y

theorem Running.progress (h : Running D F p q L T z)
    (he : advance L T p q z = .inl z') : Progress D F p q L T z z' := by
  rcases z with ⟨⟨S,⟨x,y⟩,a,b,c⟩,d,m⟩
  dsimp only [advance] at he
  cases m with
  | some u =>
    rcases u with ⟨i,st⟩
    cases he
    exact visiting h
  | none =>
    dsimp only at he
    cases hh : root L S a with
    | none => rw [hh] at he; contradiction
    | some i =>
      rw [hh] at he
      cases he
      obtain ⟨⟨hi,hi'⟩,_⟩ := first_some hh
      have h₁ := retire hi' (show 0 < L by
        have := h.pos; have := h.room; dsimp only at *; omega)
      refine ⟨⟨h.valid,h.good,h.band,h.pos,h.room,h.top,Prefix.root hi,hi'⟩,?_,rfl,Transfer.refl S y⟩
      dsimp only [remaining,live,depth,List.length_nil]
      omega

end WLMI.Layer
end

/-! # One complete blocking phase, including unsuccessful probes -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {L : ℕ} {z : Work K r n} {w : Wt n}

def weight (p q : Wt n) : Wt n := fun e => p e + q e + 1

/-- A separating cut in the graph whose real slack is exactly zero. -/
def Blocked (S : Pair K r n) (w : Wt n) (x y : Wt r) :=
  ∃ U V : Fin r → Prop,
    (∀ i, S.1.2 i = none → U i) ∧ (∀ j, S.2.2 j = none → ¬ V j) ∧
    (∀ i j e, Matched S i j e → V j → U i) ∧
    (∀ i j e, Arc S i j e → w e = x i + y j + 1 → U i → V j)

theorem Good.bound (h : Good S x y a b c p q T) (ha : Arc S i j e) :
    weight p q e ≤ x i + y j + 1 :=
  add_le_add_left (add_le_add (h.l ha.1) (h.r ha.2)) _

theorem Good.flat (h : Good S x y a b c p q T) (ha : Arc S i j e)
    (he : weight p q e = x i + y j + 1) : Left S x p i e ∧ Right S y q j e := by
  unfold weight at he
  have := h.l ha.1
  have := h.r ha.2
  exact ⟨⟨ha.1,by linarith⟩,⟨ha.2,by linarith⟩⟩

theorem Good.lock (h : Good S x y a b c p q T)
    (hs : ∀ i, S.1.2 i = none → a i < L) (ht : ∀ j, S.2.2 j = none → L ≤ b j) :
    Blocked S (weight p q) x y := by
  refine ⟨fun i => a i < L,fun j => b j < L,hs,fun j hj => (ht j hj).not_gt,?_,?_⟩
  · intro i j f hm hj; rwa [(h.pair hm).2.2.1]
  · intro i j f ha hw hi
    obtain ⟨hl,hr⟩ := h.flat ha hw
    exact ((h.rt hr).trans (h.lt hl)).trans hi

structure Closed (D F : Tab K r n) (p q : Wt n) (T : ℕ) (z : Frame K r n) : Prop where
  valid : Valid D F z.1
  good : Good z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 p q T
  blocked : Blocked z.1 (weight p q) z.2.1.1 z.2.1.2

theorem Running.close (h : Running D F p q L T z)
    {u : Frame K r n} (he : advance L T p q z = .inr u) :
    u = z.1 ∧ inserted z L p q = 0 ∧ Closed D F p q T u := by
  rcases z with ⟨⟨S,⟨x,y⟩,a,b,c⟩,d,m⟩
  dsimp only [advance] at he
  cases m with
  | some t => rcases t with ⟨i,st⟩; contradiction
  | none =>
    dsimp only at he
    cases hh : root L S a with
    | some i => rw [hh] at he; contradiction
    | none =>
      rw [hh] at he
      cases he
      exact ⟨rfl,rfl,h.valid,h.good,h.good.lock
        (fun i hi => lt_of_not_ge (fun hg => first_none hh i ⟨hi,hg⟩)) h.band.sink⟩

/-- The sum of the local stack lengths executed, not a padded r per call. -/
def pivots (L T : ℕ) (p q : Wt n) : ℕ → Work K r n → ℕ
  | 0, _ => 0
  | k+1, z => inserted z L p q + match advance L T p q z with
    | .inl z' => pivots L T p q k z'
    | .inr _ => 0

theorem Running.run (h : Running D F p q L T z) {fuel : ℕ} (hf : remaining L z < fuel) :
    ∃ u, loop (advance L T p q) fuel z = some u ∧ Closed D F p q T u ∧
      u.2.1.1 = z.1.2.1.1 ∧ Transfer z.1.1 z.1.2.1.2 u.1 u.2.1.2 (pivots L T p q fuel z) := by
  induction fuel generalizing z with
  | zero => omega
  | succ k ih =>
    rw [loop,pivots]
    cases he : advance L T p q z with
    | inr u =>
      obtain ⟨rfl,hn,hc⟩ := h.close he
      exact ⟨_,rfl,hc,rfl,by rw [hn]; exact Transfer.refl _ _⟩
    | inl z' =>
      obtain ⟨hh,hl,hx,hg⟩ := h.progress he
      obtain ⟨v,hv,hc,hy,hm⟩ := ih hh (by omega)
      exact ⟨v,hv,hc,hy.trans hx,hg.trans hm⟩

def floor (r n : ℕ) := r+n+2
def limit (r n : ℕ) := 2*(r+n)+1

def block (T : ℕ) (p q : Wt n) (z : Frame K r n) :=
  (loop (advance (floor r n) T p q) (limit r n) (z,1,none)).getD z

def count (T : ℕ) (p q : Wt n) (z : Frame K r n) :=
  pivots (floor r n) T p q (limit r n) (z,1,none)

structure Start (D F : Tab K r n) (p q : Wt n) (T : ℕ) (z : Frame K r n) : Prop where
  valid : Valid D F z.1
  good : Good z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 p q T
  band : Band z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 1 (floor r n)
  top : floor r n ≤ T

theorem Start.running {u : Frame K r n} (h : Start D F p q T u) :
    Running D F p q (floor r n) T (u,1,none) := by
  refine ⟨h.valid,h.good,h.band,Nat.zero_lt_one,?_,h.top,True.intro⟩
  have := live_le (floor r n) u.2.2.1 u.2.2.2.2
  dsimp only [floor] at *
  omega

theorem Start.complete {u : Frame K r n} (h : Start D F p q T u) :
    Closed D F p q T (block T p q u) ∧ (block T p q u).2.1.1 = u.2.1.1 ∧
      Transfer u.1 u.2.1.2 (block T p q u).1 (block T p q u).2.1.2 (count T p q u) := by
  have hl : remaining (floor r n) (u,1,none) < limit r n := by
    dsimp only [remaining,depth,limit]
    have := live_le (floor r n) u.2.2.1 u.2.2.2.2
    omega
  obtain ⟨v,hv,hc,he,hm⟩ := h.running.run hl
  rw [block,hv]
  exact ⟨hc,he,hm⟩

theorem Start.progress {u : Frame K r n} (h : Start D F p q T u)
    (ha : ¬ Blocked u.1 (weight p q) u.2.1.1 u.2.1.2) :
    (picked u.1.1.2).card < (picked (block T p q u).1.1.2).card := by
  obtain ⟨hc,he,hm⟩ := h.complete
  refine hm.card.lt_of_ne fun hn => ha ?_
  obtain ⟨h₁,h₂,_⟩ := hm.same hn
  simpa only [h₁,h₂,he] using hc.blocked

end WLMI.Layer
end
