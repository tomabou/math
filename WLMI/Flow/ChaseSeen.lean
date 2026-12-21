import WLMI.Flow.FlowTrace
import WLMI.Distances.PortalOpen

/-! # The frozen graph for one search in a phase with a paired partition -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}

abbrev Node (n : ℕ) := Fin n ⊕ Fin (n+n)
abbrev row (i : Fin n) : Node n := .inl i
abbrev col (e : Fin (n+n)) : Node n := .inr e
def slot (e : Fin (n+n)) := (untag e).1
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

def liveR (L : ℕ) (y : Wt n) (q : Wt (n+n)) (b : Height n) (e : Fin (n+n)) :=
  y (slot e) = q e ∧ L ≤ b (slot e)
instance : Decidable (liveR L y q b e) := by unfold liveR; infer_instance

def viable (L : ℕ) (y : Wt n) (q : Wt (n+n)) (b : Height n) (c : Height (n+n))
    (e : Fin (n+n)) := L ≤ c e ∧ liveR L y q b e
instance : Decidable (viable L y q b c e) := by unfold viable; infer_instance

def home (S : Pair K n (n+n)) (L : ℕ) (y : Wt n) (q : Wt (n+n)) (b : Height n)
    (c : Height (n+n)) : Node n → Option (Fin n)
  | .inl i => some i
  | .inr e => if viable L y q b c e then (S.2.2 (slot e)).bind (locate S.1.2) else none

open scoped Classical in
def goal (S : Pair K n (n+n)) (L : ℕ) (y : Wt n) (q : Wt (n+n)) (b : Height n)
    (c : Height (n+n)) : Finset (Node n) :=
  univ.filter fun v => match v with
    | .inl _ => False
    | .inr e => viable L y q b c e ∧ S.2.2 (slot e) = none

@[simp] theorem row_safe : row i ∉ goal S L y q b c := by simp [goal,row]
@[simp] theorem col_wins : col e ∈ goal S L y q b c ↔
    viable L y q b c e ∧ S.2.2 (slot e) = none := by simp [goal,col]

theorem unique_slot {g : Fin (n+n)} (a : slot e = slot f) (k : slot g = slot f)
    (ne : e ≠ f) (ng : g ≠ f) : e = g := by
  have key {e f : Fin (n+n)} (a : slot e = slot f) (b : (untag e).2 = (untag f).2) :
      e = f := by simpa using congrArg tag (Prod.ext a b)
  have x := mt (key a) ne
  have y := mt (key k) ng
  exact key (a.trans k.symm) (by cases he : (untag e).2 <;> cases hf : (untag f).2 <;>
    cases hg : (untag g).2 <;> simp_all)

theorem matched_slot (hs : S.2.1 = partition K n) (hv : Valid D (partition K n) S)
    (hj : S.2.2 j = some f) : j = slot f := by
  have h := hv.bb j f hj j
  rw [hs,partition,ite_eq_left rfl] at h
  by_contra hn; unfold slot at hn; simp [hn] at h

theorem right_iff (hs : S.2.1 = partition K n) :
    Right S y q j e ↔ j = slot e ∧ y (slot e) = q e := by
  rw [Right,hs,partition]
  by_cases he : j = slot e
  · subst j; simp [slot]
  · simp [slot] at he; simp [slot,he]

theorem right_eq (hs : S.2.1 = partition K n) :
    chooseR L S y q b e = if liveR L y q b e then some (slot e) else none := by
  unfold chooseR
  split
  · next he =>
    apply first_eq ⟨(right_iff hs).mpr ⟨rfl,he.1⟩,he.2⟩
    intro j h
    rw [((right_iff hs).mp h.1).1]
  · next he =>
    cases hz : first b (fun j => Right S y q j e ∧ L ≤ b j) with
    | none => rfl
    | some j =>
      obtain ⟨⟨r,t⟩,_⟩ := first_some hz
      obtain ⟨rfl,w⟩ := (right_iff hs).mp r
      exact (he ⟨w,t⟩).elim

theorem drop_eq (hv : Valid D (partition K n) S) (hm : Matched S i j f) :
    dropB S b i d = Function.update b j d := by
  funext u
  unfold dropB
  rw [hm.1]
  by_cases he : u = j
  · subst u; simp [hm.2]
  · have hh : S.2.2 u ≠ some f := fun t => he (hv.bb.unique t hm.2)
    simp [hh,he]

def ArcTo (S : Pair K n (n+n)) (x : Wt n) (p : Wt (n+n)) (L : ℕ)
    (c : Height (n+n)) (a : Option (Fin n)) (e : Fin (n+n)) :=
  ∃ i, a = some i ∧ Left S x p i e ∧ L ≤ c e

def Desc (c : Height (n+n)) (u v : Node n) : Prop :=
  ∃ e f, u = col e ∧ v = col f ∧ priority c f ≤ priority c e

structure Neighbors (G : Node n → List (Node n)) (S : Pair K n (n+n))
    (x : Wt n) (p : Wt (n+n)) (L : ℕ) (c : Height (n+n))
    (src : Node n → Option (Fin n)) : Prop where
  mem : ∀ v w, w ∈ G v ↔ ∃ e, w = col e ∧ ArcTo S x p L c (src v) e
  order : ∀ v, (G v).Pairwise (Desc c)

def Graph (G : Node n → List (Node n)) (S : Pair K n (n+n)) (x y : Wt n)
    (p q : Wt (n+n)) (L : ℕ) (b : Height n) (c : Height (n+n)) :=
  Neighbors G S x p L c (home S L y q b c)

structure Roots (l : Lab n (n+n)) (L : ℕ) (a : Height n) (r : List (Fin n)) : Prop where
  nodup : r.Nodup
  order : r.Pairwise (fun i j => priority a j ≤ priority a i)
  mem : ∀ i, i ∈ r ↔ l i = none ∧ L ≤ a i

end WLMI.Chase
end

/-! # Priority scans of the frozen graph -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

theorem graph (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n))
    (L : ℕ) (b : Height n) (c : Height (n+n)) :
    ∃ G, Graph G S x y p q L b c := by
  classical
  let R := fun i j => decide (priority c j ≤ priority c i)
  let g := fun z => (univ.filter (ArcTo S x p L c (home S L y q b c z))).toList
  refine ⟨fun z => ((g z).mergeSort R).map col,?_,?_⟩
  · intro v w
    simp only [List.mem_map,(List.mergeSort_perm _ _).mem_iff,g,mem_toList,Finset.mem_filter,mem_univ,
      true_and]
    exact exists_congr (fun _ => by tauto)
  · intro v
    have f : ((g v).mergeSort R).Pairwise (fun i j => R i j) :=
      List.pairwise_mergeSort (le:=R)
        (by intro a b c; simp only [R,decide_eq_true_eq]; exact fun h k => k.trans h)
        (by intro a b; simp only [R,Bool.or_eq_true,decide_eq_true_eq]; exact le_total ..) _
    exact f.map col (fun i j h => ⟨i,j,rfl,rfl,of_decide_eq_true h⟩)

theorem Desc.better (h : Desc c (col e) (col f)) : priority c f ≤ priority c e := by
  obtain ⟨g,t,a,b,u⟩ := h
  simp only [col,Sum.inr.injEq] at a b
  subst g; subst t; exact u

def Eligible (S : Pair K n (n+n)) (x : Wt n) (p : Wt (n+n)) (L : ℕ)
    (c : Height (n+n)) (o : Option (Fin n)) (I A : Finset (Node n)) (e : Fin (n+n)) :=
  ArcTo S x p L c o e ∧ col e ∈ I ∧ col e ∈ A

variable {I : Finset (Node n)}

theorem in_send (k : Neighbors G S x p L c src) :
    ask (col e) ∈ send G I z ↔ ArcTo S x p L c (src z) e ∧ col e ∈ I := by
  constructor
  · intro h
    obtain ⟨_,u,w⟩ := mem_send h
    obtain ⟨f,a,r⟩ := (k.mem _ _).mp w
    have s : e = f := Sum.inr.inj a
    subst f; exact ⟨r,u⟩
  · intro h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨(k.mem _ _).mpr ⟨e,rfl,h.1⟩,
      decide_eq_true h.2⟩,rfl⟩

theorem none_iff (k : Neighbors G S x p L c src) :
    front G I A z = none ↔ ∀ e, ¬ Eligible S x p L c (src z) I A e := by
  constructor
  · intro a e h
    exact front_none a _ ((in_send k).mpr ⟨h.1,h.2.1⟩) h.2.2
  · intro h
    apply List.find?_eq_none.mpr
    intro a ha hv
    obtain ⟨_,u,w⟩ := mem_send ha
    obtain ⟨e,r,g⟩ := (k.mem _ _).mp w
    exact h e ⟨g,r ▸ u,r ▸ of_decide_eq_true hv⟩

theorem fr_max (k : Neighbors G S x p L c src) (a : front G I A z = some (ask (col e))) :
    Eligible S x p L c (src z) I A e ∧
      ∀ f, Eligible S x p L c (src z) I A f → priority c f ≤ priority c e := by
  obtain ⟨u,v,g,hu,hz,_,ha⟩ := front_some a
  obtain ⟨he,he'⟩ := (in_send k).mp (List.mem_of_find?_eq_some a)
  refine ⟨⟨he,he',ha⟩,fun f hf => ?_⟩
  have d : (send G I z).Pairwise (fun a b => Desc c a.2 b.2) :=
    ((k.order z).filter _).map ask (fun _ _ h => h)
  rw [g,List.pairwise_append,List.pairwise_cons] at d
  have w : ask (col f) ∈ send G I z := (in_send k).mpr ⟨hf.1,hf.2.1⟩
  rw [g] at w
  rcases List.mem_append.mp w with t|t
  · exact (hz _ t hf.2.2).elim
  rcases List.mem_cons.mp t with t|t
  · have he : f = e := Sum.inr.inj (congrArg Prod.snd t)
    subst f; exact le_rfl
  · exact Desc.better (d.2.1.1 _ t)

theorem fr_choice (k : Neighbors G S x p L c src) (I A : Finset (Node n)) (z : Node n) :
    front G I A z = none ∨ ∃ e, front G I A z = some (ask (col e)) := by
  rcases choice G I A z with g|⟨j,h⟩
  · exact .inl g
  · obtain ⟨e,r,_⟩ := (k.mem _ _).mp (mem_send (List.mem_of_find?_eq_some h)).2.2
    exact .inr ⟨e,by rw [h]; exact congrArg some (congrArg ask r)⟩

theorem fr_best (k : Neighbors G S x p L c src)
    (a : Eligible S x p L c (src z) I A e)
    (g : ∀ f, Eligible S x p L c (src z) I A f → priority c f ≤ priority c e) :
    front G I A z = some (ask (col e)) := by
  rcases fr_choice k I A z with h|⟨f,h⟩
  · exact ((none_iff k).mp h e a).elim
  obtain ⟨hf,u⟩ := fr_max k h
  have he : f = e :=
    congrArg (fun z : Lex (ℕ × Fin (n+n)) => (ofLex z).2) (le_antisymm (g _ hf) (u _ a))
  rwa [← he]

theorem no_source (k : Neighbors G S x p L c src) (hz : src z = none) :
    front G I A z = none := by
  apply (none_iff k).mpr
  rintro _ ⟨⟨_,h,_⟩,_⟩
  rw [hz] at h; contradiction

end WLMI.Chase
end

/-! # The root list and the stack of still preferred labels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

theorem Roots.head (h : Roots S.1.2 L a (i::r)) : root L S a = some i := by
  apply first_eq ((h.mem i).mp List.mem_cons_self)
  intro u hu
  rcases List.mem_cons.mp ((h.mem _).mpr hu) with rfl|g
  · exact le_rfl
  exact (List.pairwise_cons.mp h.order).1 u g

theorem Roots.stop (h : Roots S.1.2 L a []) : root L S a = none := by
  cases k : root L S a with
  | none => rfl
  | some u => exact (List.not_mem_nil ((h.mem u).mpr (first_some k).1)).elim

theorem Roots.tail {l : Lab n (n+n)} (h : Roots l L a (i::r)) (hd : d < L) :
    Roots l L (Function.update a i d) r := by
  obtain ⟨hh,hn⟩ := List.nodup_cons.mp h.nodup
  refine ⟨hn,?_,fun j => ?_⟩
  · apply (List.pairwise_cons.mp h.order).2.imp_of_mem
    intro u v hu hv t
    have h₁ : u ≠ i := by rintro rfl; contradiction
    have h₂ : v ≠ i := by rintro rfl; contradiction
    simpa [priority,h₁,h₂] using t
  · by_cases g : j = i
    · subst j; simp [hh,hd.not_ge]
    · simpa [g] using h.mem j

theorem Roots.freeze {l : Lab n (n+n)} (h : Roots l L a r) (hi : l i = some e) (d : ℕ) :
    Roots l L (Function.update a i d) r := by
  have hh : i ∉ r := fun g => by have := ((h.mem _).mp g).1; simp [hi] at this
  refine ⟨h.nodup,?_,fun j => ?_⟩
  · apply h.order.imp_of_mem
    intro u v hu hv t
    have h₁ : u ≠ i := by rintro rfl; contradiction
    have h₂ : v ≠ i := by rintro rfl; contradiction
    simpa [priority,h₁,h₂] using t
  · by_cases g : j = i
    · subst j; simp [hh,hi]
    · simpa [g] using h.mem j

def nodes (i : Fin n) : Stack n (n+n) → List (Node n)
  | [] => [row i]
  | (u,_,e)::st => col e :: nodes u st

def leaders (i : Fin n) : Stack n (n+n) → List (Fin n)
  | [] => [i]
  | (u,_,_)::st => leaders u st

def stackV : Mode n (n+n) → List (Node n)
  | none => []
  | some (i,st) => nodes i st
def leader : Mode n (n+n) → List (Fin n)
  | none => []
  | some (i,st) => leaders i st

/-- A stronger stack condition than height maximality. It preserves ties by index. -/
inductive Locked (S : Pair K n (n+n)) (x : Wt n) (p : Wt (n+n)) (L : ℕ)
    (c : Height (n+n)) (src : Node n → Option (Fin n)) :
    Fin n → Stack n (n+n) → Prop
  | root {i : Fin n} (hr : S.1.2 i = none) (h : src (row i) = some i) : Locked S x p L c src i []
  | push {i u : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
      (hm : Matched S i (slot e) f) (h : src (col e) = some i)
      (ha : chooseL L S x p c u = some e)
      (k : Locked S x p L c src u st) : Locked S x p L c src i ((u,slot e,e)::st)

def Path (S : Pair K n (n+n)) (x : Wt n) (p : Wt (n+n)) (L : ℕ)
    (c : Height (n+n)) (src : Node n → Option (Fin n)) : Mode n (n+n) → Prop
  | none => True
  | some (i,st) => Locked S x p L c src i st

theorem Locked.top (k : Locked S x p L c src i st) :
    ∃ v s, nodes i st = v::s ∧ src v = some i := by
  cases k with
  | root _ h | push _ h _ _ => exact ⟨_,_,rfl,h⟩

theorem stays (ha : chooseL L S x p c u = some e) (hne : e ≠ f) (hd : d < L) :
    chooseL L S x p (Function.update c f d) u = some e := by
  obtain ⟨⟨he,hl⟩,g⟩ := first_some ha
  apply first_eq ⟨he,by simpa [hne] using hl⟩
  rintro j ⟨hj,hk⟩
  have hv : j ≠ f := by rintro rfl; rw [update_self] at hk; omega
  simp only [priority,update_of_ne hne,update_of_ne hv]
  rw [update_of_ne hv] at hk
  exact g j ⟨hj,hk⟩

theorem Locked.stays (k : Locked S x p L c src i st)
    (hne : col f ∉ nodes i st) (hd : d < L) :
    Locked S x p L (Function.update c f d) src i st := by
  induction k with
  | root a b => exact .root a b
  | @push i u e f' st a b h _ ih =>
    rw [nodes,List.mem_cons,not_or] at hne
    exact .push a b (Chase.stays h (by rintro rfl; exact hne.1 rfl) hd) (ih hne.2)

theorem stacked (g : Layer.Good S x y a b c p q T)
    (k : Prefix S x y b c p q i st) (he : col e ∈ nodes i st) : a i < c e := by
  induction k with
  | root => simp [nodes,col,row] at he
  | push hm z _ ih =>
    rw [nodes,List.mem_cons] at he
    obtain ⟨h₁,h₂⟩ := g.higher hm z
    rcases he with he|he
    · exact (Sum.inr.inj he).symm ▸ h₁
    · exact (h₁.trans h₂).trans (ih he)

theorem not_stacked (g : Layer.Good S x y a b c p q T)
    (k : Prefix S x y b c p q i st) (he : Left S x p i e) : col e ∉ nodes i st :=
  fun h => (g.lt he).not_gt (stacked g k h)

end WLMI.Chase
end

/-! # Relating the live priority arrays to unvisited vertices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Finset Layer Flow
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b b₀ : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {st : Stack n (n+n)}
variable {A : Finset (Node n)} {r : List (Fin n)}
   {s : List (Tok (Node n))} {m : Mode n (n+n)} {G : Node n → List (Node n)}

variable {src : Node n → Option (Fin n)} {z : Node n}

structure Seen (L : ℕ) (b₀ : Height n) (c₀ : Height (n+n))
    (A : Finset (Node n)) (b : Height n) (c : Height (n+n)) (vs : List (Node n)) : Prop where
  fresh : ∀ e, col e ∈ A → c e = c₀ e
  right : ∀ e, col e ∈ A → L ≤ c₀ e → b (slot e) = b₀ (slot e)
  held : ∀ e, L ≤ c e → col e ∉ A → col e ∈ vs
  used : ∀ e, col e ∈ vs → col e ∉ A

variable {vs : List (Node n)}

theorem Seen.start (L : ℕ) (b : Height n) (c : Height (n+n)) : Seen L b c univ b c [] :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun e _ h => (h (mem_univ _)).elim,by simp⟩

theorem Seen.beginRow (f : Seen L b₀ c₀ A b c []) (i : Fin n) :
    Seen L b₀ c₀ (A.erase (row i)) b c [row i] := by
  refine ⟨fun _ g => f.fresh _ (mem_erase.mp g).2,fun _ g => f.right _ (mem_erase.mp g).2,
    fun e g h => ?_,by simp [row,col]⟩
  exact List.mem_cons_of_mem _ (f.held _ g (fun w => h (mem_erase.mpr ⟨by simp [col,row],w⟩)))

theorem Seen.endRow (f : Seen L b₀ c₀ A b c [row i]) :
    Seen L b₀ c₀ A b c [] := by
  exact ⟨f.fresh,f.right,fun e g h => by simpa [row,col] using f.held e g h,by simp⟩

theorem Seen.push (f : Seen L b₀ c₀ A b c vs) (e : Fin (n+n)) :
    Seen L b₀ c₀ (A.erase (col e)) b c (col e::vs) := by
  refine ⟨fun _ g => f.fresh _ (mem_erase.mp g).2,fun _ g => f.right _ (mem_erase.mp g).2,
    fun j g h => ?_,fun j g h => ?_⟩
  · by_cases t : col j = col e
    · exact List.mem_cons.mpr (.inl t)
    · exact List.mem_cons_of_mem _ (f.held j g (fun w => h (mem_erase.mpr ⟨t,w⟩)))
  · exact (List.mem_cons.mp g).elim (mem_erase.mp h).1 (fun w => f.used j w (mem_erase.mp h).2)

theorem Seen.kill (f : Seen L b₀ c₀ A b c (col e::vs)) (hd : d < L) :
    Seen L b₀ c₀ A b (update c e d) vs := by
  have h := f.used e List.mem_cons_self
  refine ⟨fun j g => ?_,f.right,fun j g h => ?_,fun j g => f.used _ (List.mem_cons_of_mem _ g)⟩
  · have t : j ≠ e := by rintro rfl; contradiction
    rw [update_of_ne t,f.fresh j g]
  · have t : j ≠ e := by rintro rfl; rw [update_self] at g; omega
    rw [update_of_ne t] at g
    exact (List.mem_cons.mp (f.held j g h)).resolve_left (fun a => t (Sum.inr.inj a))

theorem Seen.pop (f₀ : Seen L b₀ c₀ A b c (col e::vs))
    (hs : S.2.1 = partition K n) (hv : Valid D (partition K n) S)
    (g : Layer.Good S x y a b c p q T) (hm : Matched S i (slot e) f)
    (he : L ≤ c e) (hd : d+1 < L) :
    Seen L b₀ c₀ A (update b (slot e) d) (update c e (d+1)) vs := by
  have k := f₀.kill hd
  refine ⟨k.fresh,fun j hj gj => ?_,k.held,k.used⟩
  have z : c f = 0 := (g.pair hm).2.2.2
  have hf : slot e = slot f := matched_slot hs hv hm.2
  have lj := gj.trans (f₀.fresh j hj).ge
  have u : slot j ≠ slot e := by
    intro w
    have h' := unique_slot (w.trans hf) hf (by rintro rfl; omega) (by rintro rfl; omega)
    subst j
    exact f₀.used e List.mem_cons_self hj
  rw [update_of_ne u]
  exact f₀.right j hj gj

theorem Seen.eligible (ha : Seen L b₀ c₀ A b c (nodes i st))
    (g : Layer.Good S x y a b c p q T) (k : Prefix S x y b c p q i st) :
    (Left S x p i e ∧ L ≤ c e) ↔ Eligible S x p L c₀ (some i) univ A e := by
  constructor
  · rintro ⟨h,t⟩
    have hz : col e ∈ A := by
      by_contra hn; exact not_stacked g k h (ha.held e t hn)
    exact ⟨⟨i,rfl,h,t.trans (ha.fresh e hz).le⟩,mem_univ _,hz⟩
  · rintro ⟨⟨u,h,z,v⟩,_,t⟩
    cases h; exact ⟨z,v.trans (ha.fresh e t).ge⟩

theorem Seen.pick (ha : Seen L b₀ c₀ A b c (nodes i st))
    (g : Layer.Good S x y a b c p q T) (k : Prefix S x y b c p q i st)
    (n : Neighbors G S x p L c₀ src) (hz : src z = some i) :
    front G univ A z = (chooseL L S x p c i).map (fun e => ask (col e)) := by
  have s (e) : (Left S x p i e ∧ L ≤ c e) ↔ Eligible S x p L c₀ (src z) univ A e :=
    hz.symm ▸ ha.eligible g k
  cases a : chooseL L S x p c i with
  | none => exact (none_iff n).mpr fun e h => first_none a e ((s _).mpr h)
  | some e =>
    obtain ⟨u,v⟩ := first_some a
    have he := (s e).mp u
    apply fr_best n he
    intro f hf
    have l := v _ ((s f).mpr hf)
    simp only [priority,ha.fresh f hf.2.2,ha.fresh e he.2.2] at l
    exact l

end WLMI.Chase
end
