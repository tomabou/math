import NR53.RidgeRound
import NR53.LabelCode
import NR53.TapeCost

/-! Relate each stored boundary to the final hit by timestamp.
The very last round may have stopped before visiting every slot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
section
open UMP.HI UMP.HI.Config UMP.HI.Model Finset
variable {V F : Type} {s t : UMP.HI.State V F} {c : Config V}
  {x y b : V} {k j : ℕ} {H K : Finset V} {mask : V → Bool}

section
variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {P : UMP.HI.State V F → Prop} {E : Finset (V × V)}
    {A : V → V → F}
variable {R : ℕ → UMP.HI.State V F} {a : ℕ}

section

structure Series (c : Config V) (a : ℕ) (R : ℕ → UMP.HI.State V F) : Prop where
  empty : (R 0).cuts = ∅
  rungs : ∀ k < a, ∀ H, Top (R (k+1)) H ↔ Shows c (R (k+1)) H
  time : ∀ k ≤ a, (c.view (R (k+1))).Timed k
  past : ∀ k ≤ a, Earlier k (c.view (R k)) (c.view (R (k+1)))

theorem Tracker.series (q : Tracker c A)
    (done : ∀ k ≤ a, c.before A k = .done (c.before A k).state) :
    Series c a (fun k => (c.before A k).state) :=
  ⟨rfl,fun _ l => (q.classify (done _ l)).1,
    fun _ l => (q.round (done _ l)).2,fun _ l => (q.round (done _ l)).1⟩

namespace Series
variable (u : Series c a R)
include u

omit [DecidableEq V] [Fintype V] [Field F] [DecidableEq F] in
theorem across (w : k ≤ j) (h : j ≤ a+1) :
    Earlier k (c.view (R k)) (c.view (R j)) := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero w
    exact .refl _ _
  | succ j ih =>
    rcases eq_or_lt_of_le w with e|l
    · rw [e]
      exact .refl _ _
    exact (ih (by omega) (by omega)).trans (u.past _ (by omega)) (by omega)

omit [DecidableEq V] [Fintype V] [Field F] [DecidableEq F] in
theorem time_lt (w : k ≤ a+1) (m : H ∈ (R k).cuts) : (R k).tick H < k := by
  cases k with
  | zero => rw [u.empty] at m;exact (notMem_empty _ m).elim
  | succ k => exact Nat.lt_succ_of_le ((u.time k (by omega)).bound H m)

omit [DecidableEq V] [Fintype V] [Field F] [DecidableEq F] in
theorem seen (w : k ≤ a+1) :
    H ∈ (R k).cuts ↔ H ∈ (R (a+1)).cuts ∧ (R (a+1)).tick H < k := by
  have g := u.across w le_rfl
  constructor
  · intro m
    have l := u.time_lt w m
    obtain ⟨e,n⟩ := (g _ l H).mp ⟨m,rfl⟩
    exact ⟨e,n.trans_lt l⟩
  · rintro ⟨m,l⟩
    exact ((g _ l H).mpr ⟨m,rfl⟩).1

end Series

end

/-! Read the entire positive laminar family from the successful search.
A cut is visible at precisely the boundaries between its two timestamps. -/
section

omit [DecidableEq F] [Field F] [Fintype V] in
theorem future (f : Model.Frame V F) :
    k < f.nextTick a H ↔ k < a ∧ ∀ K ∈ f.cuts, H ⊂ K → k < f.tick K := by
  constructor
  · intro q
    refine ⟨q.trans_le (min'_le _ _ (mem_insert_self _ _)),fun K m h =>
      q.trans_le (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨m,h⟩))))⟩
  · rintro ⟨l,u⟩
    have q : ∀ i ∈ f.above a H, k < i := by
      intro i m
      rcases mem_insert.mp m with rfl|g
      · exact l
      obtain ⟨K,e,rfl⟩ := mem_image.mp g
      exact u _ (mem_filter.mp e).1 (mem_filter.mp e).2
    exact q _ (min'_mem _ _)

namespace Series
variable (u : Series c a R)
include u

omit [Fintype V] [Field F] [DecidableEq F] in
theorem window (w : k < a) :
    Shows c (R (k+1)) H ↔ H ∈ (R (a+1)).cuts ∧
      (R (a+1)).tick H ≤ k ∧ k < (c.view (R (a+1))).nextTick a H := by
  rw [← u.rungs k w,future]
  have z : k+1 ≤ a+1 := by omega
  constructor
  · rintro ⟨m,max⟩
    obtain ⟨e,p⟩ := (u.seen z).mp m
    refine ⟨e,Nat.le_of_lt_succ p,w,fun K mk sub => ?_⟩
    change k < (R (a+1)).tick K
    by_contra! le
    exact sub.2 (max K ((u.seen z).mpr ⟨mk,Nat.lt_succ_of_le le⟩) sub.1)
  · rintro ⟨e,l,_,g⟩
    refine ⟨(u.seen z).mpr ⟨e,Nat.lt_succ_of_le l⟩,fun K mk sub => ?_⟩
    obtain ⟨m,p⟩ := (u.seen z).mp mk
    by_contra h
    exact (Nat.not_lt_of_le (Nat.le_of_lt_succ p)) (g K m ⟨sub,h⟩)

def Live (c : Config V) (a : ℕ) (R : ℕ → UMP.HI.State V F) :=
  (c.frozen (R (a+1)) a).positivePart.cuts

omit [Fintype V] [Field F] [DecidableEq F] in
theorem live_iff :
    H ∈ Live c a R ↔ ∃ k < a, Shows c (R (k+1)) H := by
  change H ∈ ((R (a+1)).cuts.filter fun L =>
    0 < ((c.view (R (a+1))).nextTick a L:ℤ) - ((R (a+1)).tick L:ℤ)) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨m,g⟩
    have l : (R (a+1)).tick H < (c.view (R (a+1))).nextTick a H := by omega
    have z := ((future _).mp l).1
    exact ⟨_,z,(u.window z).mpr ⟨m,le_rfl,l⟩⟩
  · rintro ⟨k,w,ok⟩
    obtain ⟨m,l,g⟩ := (u.window w).mp ok
    exact ⟨m,by omega⟩

end Series

end

end

/-! Detect a genuinely new class with two scalar passes. Compare
all previous labels with the label at one chosen member of each current
class. A change of representative alone cannot trigger a false event. -/
section

abbrev Tags := Mem ℕ

def report (u v l : Tags) (i : ℕ) :=
  if u i = 0 then v i else if u i = u (l (v i)) then 0 else v i

def delta (n : ℕ) (u v : Tags) : Mem Bool :=
  Tape.mark (report u v (Refine.last v n)) (n,id)

theorem delta_iff {n b : ℕ} {u v : Tags} :
    delta n u v (b+1) = true ↔
      ∃ i < n, v i = b+1 ∧ (u i = 0 ∨ u i ≠ u (Refine.last v n (b+1))) := by
  rw [delta,Tape.mark_iff]
  simp only [id,report]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  by_cases h : u i = 0
  · simp [h]
  · rw [ite_eq_right h]
    by_cases e : v i = b+1
    · simp [e,h]
    · split <;> simp [e]

theorem delta_of_le {n b : ℕ} {u v : Tags}
    (ne : ∃ i < n, v i = b+1) :
    delta n u v (b+1) = false ↔
      ∃ j, ∀ i < n, v i = b+1 → u i = j+1 := by
  rw [Bool.eq_false_iff,ne_eq,delta_iff]
  obtain ⟨i,w,m⟩ := ne
  have e := Refine.last_mem v w
  rw [m] at e
  constructor
  · intro bad
    let t := u (Refine.last v n (b+1))
    have h : t ≠ 0 := fun z => bad ⟨_,e.1,e.2,.inl z⟩
    refine ⟨t-1,fun a ha g => ?_⟩
    have f : u a = t := by
      by_contra l
      exact bad ⟨a,ha,g,.inr l⟩
    omega
  · rintro ⟨j,h⟩ ⟨a,p,g,d⟩
    rw [h _ p g,h _ e.1 e.2] at d
    simp at d

variable {I : Type*} [Field F] [DecidableEq F] {T : I → ℝ}

theorem paid_delta (n : I → ℕ) (u v : I → Tags) (ht : Budget T)
    (le : ∀ i, (n i : ℝ) ≤ T i) :
    Paid F (fun i => (n i,u i,v i)) (fun i => delta (n i) (u i) (v i)) T := by
  let a := fun i => (n i,u i,v i)
  have f := Fixed.var (F := F) (X := (ℕ × Tags × Tags) × ℕ)
  have l := Refine.paid_last Fixed.left (f.fst.snd.snd.get f.snd) a ht le
  apply (Paid.input.pair l).seq
  have z := Fixed.var (F := F) (X := (((ℕ × Tags × Tags) × Tags) × ℕ) × Mem Bool)
  have u := z.fst.fst.fst.snd.fst
  have v := z.fst.fst.fst.snd.snd.get z.fst.snd
  have i := u.get z.fst.snd
  have j := u.get (z.fst.fst.snd.get v)
  have g := (i.eq (.num 0)).by_test v ((i.eq j).by_test (.num 0) v)
  exact Fixed.left.fst.payScan (Fixed.bit false).empty
    (z.snd.put g (.bit true)) _ ht le

end

/-! A new-class event occurs exactly at the first visible round.
The proof uses maximality, so an old cut is never counted twice. -/
section
variable [DecidableEq V] [Fintype V] {a n i l : ℕ} {g : Mem Tags}
   {R : ℕ → UMP.HI.State V F} {e : V ≃ Fin n}

def part (e : V ≃ Fin n) (v : Tags) (i : ℕ) :=
  Finset.univ.filter fun x => v (e x).val = i+1

omit [DecidableEq V] in
theorem in_part {g' : Tags} : x ∈ part e g' i ↔ g' (e x).val = i+1 := by simp [part]

def Classes (e : V ≃ Fin n) (v : Tags) (s : UMP.HI.State V F) :=
  ∀ H, Top s H ↔ H.Nonempty ∧ ∃ i, H = part e v i

structure Archive (c : Config V) (e : V ≃ Fin n) (a : ℕ)
    (R : ℕ → UMP.HI.State V F) (g : Mem Tags) : Prop where
  series : Series c a R
  groups : ∀ k ≤ a, Classes e (g k) (R k)
  bound : ∀ k ≤ a, ∀ j < n, g k j ≤ n

omit [DecidableEq V] in
theorem old_class {u v : Tags} (h : (part e v i).Nonempty) :
    delta n u v (i+1) = false ↔ ∃ j, part e v i ⊆ part e u j := by
  obtain ⟨x,hx⟩ := h
  rw [delta_of_le ⟨(e x).val,(e x).isLt,in_part.mp hx⟩]
  refine exists_congr fun j => ?_
  constructor
  · exact fun q y hy => in_part.mpr (q _ (e y).isLt (in_part.mp hy))
  · intro sub m l g
    let y := e.symm ⟨m,l⟩
    have hy : (e y).val = m := by simp [y]
    have a := in_part.mp (sub (show y ∈ part e v i by rw [in_part,hy];exact g))
    rw [hy] at a
    exact a

omit [DecidableEq V] in
theorem has_event {u v : Tags} (h : delta n u v (i+1) = true) (e : V ≃ Fin n) :
    (part e v i).Nonempty := by
  obtain ⟨x,l,hx,_⟩ := delta_iff.mp h
  exact ⟨e.symm ⟨x,l⟩,by simpa [in_part] using hx⟩

namespace Archive
variable [Field F] [DecidableEq F] (w : Archive c e a R g)
include w

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem previous (l : k < a) (p : Top (R (k+1)) H) :
    H ∈ (R k).cuts ↔ Top (R k) H := by
  refine ⟨fun h => ⟨h,fun K m sub => ?_⟩,fun g => g.1⟩
  obtain ⟨mem,d⟩ := (w.series.seen (by omega : k ≤ a+1)).mp m
  exact p.2 _ ((w.series.seen (by omega : k+1 ≤ a+1)).mpr ⟨mem,by omega⟩) sub

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem repeat_iff (l : k < a) (h : (part e (g (k+1)) i).Nonempty) :
    delta n (g k) (g (k+1)) (i+1) = false ↔ part e (g (k+1)) i ∈ (R k).cuts := by
  have t := (w.groups (k+1) l _).mpr ⟨h,i,rfl⟩
  rw [old_class h,w.previous l t]
  constructor
  · rintro ⟨j,sub⟩
    have m := (w.groups k l.le _).mpr ⟨h.mono sub,j,rfl⟩
    obtain ⟨y,d⟩ := (w.series.seen (by omega : k ≤ a+1)).mp m.1
    have eq := sub.antisymm
      (t.2 _ ((w.series.seen (by omega : k+1 ≤ a+1)).mpr ⟨y,by omega⟩) sub)
    rw [eq]
    exact m
  · intro x
    obtain ⟨j,q⟩ := ((w.groups k l.le _).mp x).2
    exact ⟨j,q.subset⟩

omit [Field F] [DecidableEq F] in
theorem born (l : k < a) (h : delta n (g k) (g (k+1)) (i+1) = true) :
    part e (g (k+1)) i ∈ Series.Live c a R ∧
      (R (a+1)).tick (part e (g (k+1)) i) = k := by
  have ne := has_event h e
  have t := (w.groups (k+1) l _).mpr ⟨ne,i,rfl⟩
  refine ⟨w.series.live_iff.mpr ⟨k,l,(w.series.rungs _ l _).mp t⟩,?_⟩
  obtain ⟨m,d⟩ := (w.series.seen (by omega : k+1 ≤ a+1)).mp t.1
  have z := (w.repeat_iff l ne).not.mp (by rw [h]; decide)
  rw [w.series.seen (by omega : k ≤ a+1)] at z
  exact le_antisymm (Nat.le_of_lt_succ d) (le_of_not_gt fun lt => z ⟨m,lt⟩)

omit [Field F] [DecidableEq F] in
theorem covers (h : H ∈ Series.Live c a R) :
    ∃ k < a, ∃ i < n, delta n (g k) (g (k+1)) (i+1) = true ∧
      H = part e (g (k+1)) i := by
  obtain ⟨j,hj,ok⟩ := w.series.live_iff.mp h
  obtain ⟨m,l,d⟩ := (w.series.window hj).mp ok
  let k := (R (a+1)).tick H
  have hk : k < a := l.trans_lt hj
  have t := (w.series.window hk).mpr ⟨m,le_rfl,l.trans_lt d⟩
  obtain ⟨⟨x,hx⟩,i,u⟩ := (w.groups (k+1) hk H).mp ((w.series.rungs k hk H).mpr t)
  rw [u,in_part] at hx
  have g₀ := w.bound _ hk _ (e x).isLt
  rw [hx] at g₀
  refine ⟨k,hk,i,g₀,?_,u⟩
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have miss := (w.repeat_iff hk ⟨x,in_part.mpr hx⟩).mp bad
  rw [← u] at miss
  exact Nat.lt_irrefl _ ((w.series.seen (by omega : k ≤ a+1)).mp miss).2

end Archive

end

end

/-! Assign a positive scalar tag to each member of a visible cut.
Single points, plain discovered pairs and the bud itself receive zero. -/
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}

def pos (p r N : ℕ) : Vertex p r (N+1) ≃ Fin (span p r N) :=
  Equiv.ofBijective (fun x => ⟨ident x,size_id x⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => ident_inj (congrArg Fin.val e),by rw [card_span,Fintype.card_fin]⟩

def encode (p x b : ℕ) := if b < 2*p then 0 else if x = b then 0 else b+1
def labels (p n : ℕ) (u : HI.Frame F) : Tags :=
  tab 0 n (fun i => encode p i (nameOf (index u) i))

omit [DecidableEq F] in
theorem label_eq (q : Displays J S N s u) (x : Vertex p r (N+1)) :
    labels p (span p r N) u (ident x) = encode p (ident x) (ident (s.block x)) := by
  have e : logFactor (Fintype.card (Vertex p r (N+1))) ≤ u.1.2.1 := by
    rw [card_span,q.book.levels]
    exact le_rfl
  rw [labels,tab_in _ _ (show ident x < span p r N from size_id x)]
  exact congrArg (encode p (ident x)) (q.block.sets.get e x)

theorem real (J : Selection p) (S : Selection r) (b : Vertex p r (N+1)) :
    (cfg J S N).real b = false ↔ ¬ident b < 2*p := by
  rcases b with ⟨i,v⟩|j|⟨i,v⟩
  all_goals try cases v
  all_goals simp [cfg,UMP.HI.Reverse.setup,ident,leg] <;> omega

omit [DecidableEq F] in
theorem named_iff (q : Displays J S N s u) (x b : Vertex p r (N+1)) :
    labels p (span p r N) u (ident x) = ident b+1 ↔
      (cfg J S N).real b = false ∧ s.block x = b ∧ x ≠ b := by
  rw [label_eq q,encode,real]
  by_cases e : s.block x = b
  · rw [e]
    by_cases h : x = b
    · simp [h]
    · simp [ident_inj.ne h,h]
  · have m := ident_inj.ne e
    split_ifs <;> simp [e,m]

omit [DecidableEq F] in
theorem label_bound (q : Displays J S N s u) (j : ℕ) (w : j < span p r N) :
    labels p (span p r N) u j ≤ span p r N := by
  obtain ⟨x,e⟩ := (pos p r N).surjective ⟨j,w⟩
  have f : ident x = j := congrArg Fin.val e
  rw [← f,label_eq q,encode]
  have h : ident (s.block x) < span p r N := size_id _
  split_ifs <;> omega

omit [DecidableEq F] in
theorem label_classes (q : Displays J S N s u) (ok : ∀ H, Top s H ↔ Shows (cfg J S N) s H) :
    Classes (pos p r N) (labels p (span p r N) u) s := by
  intro H
  rw [ok]
  constructor
  · rintro ⟨ne,b,hb,m⟩
    refine ⟨ne,ident b,Finset.ext fun x => ?_⟩
    rw [in_part,m]
    exact ((named_iff q x b).trans (and_iff_right hb)).symm
  · rintro ⟨⟨x,hx⟩,i,rfl⟩
    have h : labels p (span p r N) u (ident x) = i+1 := in_part.mp hx
    have e : ident (s.block x) = i := by
      rw [label_eq q,encode] at h
      split_ifs at h; omega
    subst i
    have k := ((named_iff q x (s.block x)).mp h).1
    refine ⟨⟨x,hx⟩,_,k,fun y => ?_⟩
    rw [in_part]
    exact (named_iff q y _).trans (and_iff_right k)

end

end NR53.Ordinary.HI.Capture
