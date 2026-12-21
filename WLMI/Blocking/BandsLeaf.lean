import WLMI.Blocking.PanelExecuted
import WLMI.Arrays.RibbonRangeCost

/-! # Partitioning the frozen graph by the sorted pivot heights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}

def below (g : Height k) (a : ℕ) := #(univ.filter fun t => g t < a)

def heights (g : Height k) (c₀ : Height (n+n)) : Height (n+n) := below g ∘ c₀

def number (k : ℕ) (C : Height (n+n)) : Node n → ℕ := Sum.elim (fun _ => k) C

def region (k : ℕ) (C : Height (n+n)) (lo w : ℕ) :=
  univ.filter (fun z : Node n => lo ≤ number k C z ∧ number k C z < lo+w)

@[simp] theorem mem_region {C : Height (n+n)} :
    z ∈ region k C lo w ↔ lo ≤ number k C z ∧ number k C z < lo+w :=
  mem_filter.trans (and_iff_right (mem_univ z))

theorem below_le (g : Height k) (v : ℕ) : below g v ≤ k := by
  simpa [below] using (card_le_univ (univ.filter fun i => g i < v))

theorem below_mono (g : Height k) : Monotone (below g) := by
  intro i j h
  exact card_le_card fun t ht => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2 : g t < i).trans_le h⟩

theorem full (g : Height k) (c₀ : Height (n+n)) (hw : k < w) :
    region k (heights g c₀) 0 w = univ := by
  ext z
  rw [mem_region]
  rcases z with i|e
  · simp [number,hw]
  · simp [number,heights,(below_le g (c₀ e)).trans_lt hw]

structure Sorted (R : Perm k) (g : Height k) : Prop where
  ok : Ordering.Correct R
  mono : Monotone (g ∘ R.1)

variable {g : Height k}

theorem Sorted.cut (hs : Sorted R g) (t : Fin k) (u : ℕ) :
    g t < u ↔ (R.2 t).val < below g u := by
  have h := Bisect.sorted_iff (v:=g) (f:=R.1) ⟨hs.ok.inj,hs.ok.onto⟩ hs.mono u (R.2 t)
  rw [hs.ok.atIndex] at h
  exact h

theorem Sorted.count (hs : Sorted R g) (u : ℕ) (hh : k ≤ 2^h) :
    Bisect.lower (fun t => decide (u ≤ g (R.1 t)) |>.not) h = below g u := by
  apply Bisect.lower_ok (below_le _ _) _ hh
  intro i
  have h := hs.cut (R.1 i) u
  simpa [hs.ok.pos,Bool.not_eq_true',decide_eq_false_iff_not] using h

open Model Model.Build
variable [DecidableEq K]

def cmp : Comparator K (Height k) ℕ k where
  value := id
  code := by apply Build.limit; chrom; decide

def permute (K : Type) [Field K] [DecidableEq K] (hk : 0 < k) (g : Height k) :=
  arrange (cmp (K:=K)) hk g

theorem sorted_ok (K : Type) [Field K] [DecidableEq K] (hk : 0 < k) (g : Height k) :
    Sorted (permute K hk g) g := ⟨Ordering.correct _ _ _,sorted (cmp (K:=K)) hk g⟩

abbrev Layout (n k : ℕ) := Perm k × Height (n+n)
abbrev RankIn (n k : ℕ) := Height k × Height (n+n)

def layout (K : Type) [Field K] [DecidableEq K] (hk : 0 < k) (z : RankIn n k) :
    Layout n k := (permute K hk z.1,heights z.1 z.2)

def layoutCode (hk : 0 < k) (hh : k ≤ 2^h) :
    Build K (@layout n k K _ _ hk) (5000*(n+k+1)*(h+1)) := by
  let f := fun z : RankIn n k × Perm k => fun (e : Fin (n+n)) (t : Fin k) => !(decide (z.1.2 e ≤ z.1.1 (z.2.1 t)))
  let a : Build K (fun z : ((RankIn n k × Perm k) × Fin (n+n)) × Fin k =>
      f z.1.1 z.1.2 z.2) 100 := by
    apply Build.limit
    · unfold f; chrom
    · decide
  apply Build.limit
  · refine' ((pair (atom .copy) ((atom .fst).seq (arrangeCode (cmp (K:=K)) hk))).seq
      (pair (atom .snd) (table (f:=fun z e => Bisect.lower (f z e) h)
      (Bisect.code (F:=fun z : (RankIn n k × Perm k) × Fin (n+n) => f z.1 z.2) a h)))).equal _
    intro x
    exact Prod.ext rfl (funext fun e => (sorted_ok K hk x.1).count (x.2 e) hh)
  · have hj := Nat.mul_le_mul_left k (show levels k ≤ h from Nat.clog_le_of_le_pow hh)
    ring_nf at hj ⊢; omega

end WLMI.Bands
end

/-! # The correction indices for a query lie between its endpoint numbers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I J : Finset (Node n)} {C : Height (n+n)}

abbrev level (B : Panel.Pack K n d k) (c₀ : Height (n+n)) := heights B.2.height c₀

structure Scene (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n)) (L : ℕ)
    (b : Height n) (c : Height (n+n)) (G : Node n → List (Node n))
    (B : Panel.Pack K n d k) (c₀ : Height (n+n)) (R : Perm k) (o : Perm (n+n)) : Prop where
  graph : Graph G S x y p q L b c
  sorted : Sorted R B.2.height
  ranked : Ranked o p c₀ (fun _ => True)
  held : Panel.Survive L c₀ c
  exact : Panel.value B = S.1.1
  zero : ∀ {e}, L ≤ c e → ∀ i, B.1.1 i ≠ some e
  down : ∀ {z v}, v ∈ G z → number k (level B c₀) v ≤ number k (level B c₀) z
  range : ∀ {i z e t}, home S L y q b c z = some i → L ≤ c e → x i = p e →
    Panel.U B i t * Panel.V B e t ≠ 0 →
    level B c₀ e ≤ (R.2 t).val ∧ (R.2 t).val < number k (level B c₀) z

theorem destination (hs : S.2.1 = partition K n) (_hv : Valid D (partition K n) S)
    (hg : Layer.Good S x y a b c p q T) (h : home S L y q b c (col e) = some i) :
    L ≤ c e ∧ L ≤ a i ∧ a i < c e := by
  simp only [home] at h
  split at h
  · next he =>
    obtain ⟨f,hf,hg'⟩ := Option.bind_eq_some_iff.mp h
    rw [(hg.pair (i:=i) (j:=slot e) (e:=f) ⟨locate_mem hg',hf⟩).2.2.1]
    exact ⟨he.1,he.2.2,hg.rt ((right_iff hs).mpr ⟨rfl,he.2.1⟩)⟩
  · contradiction

theorem scene (hs : S.2.1 = partition K n) (hv : Valid D (partition K n) S)
    (hg : Layer.Good S x y a b c p q T) (hb : Panel.Tracks B m S x a c p L T)
    (hc : Panel.Survive L c₀ c) (g : Graph G S x y p q L b c)
    (hr : Sorted R B.2.height) (ho : Ranked o p c₀ (fun _ => True)) :
    Scene S x y p q L b c G B c₀ R o := by
  refine ⟨g,hr,ho,hc,hb.exact,hb.zero,?_,?_⟩
  · intro z v hu
    obtain ⟨f,rfl,i,hi,hf,lf⟩ := (g.mem _ _).mp hu
    rcases z with u|e
    · exact below_le _ _
    · obtain ⟨le',_,ha⟩ := destination (e:=e) hs hv hg hi
      apply below_mono
      rw [← hc _ lf,← hc _ le']
      exact (hg.lt hf).trans ha |>.le
  · intro i z f t hi lf he hn
    obtain ⟨hf,_,ha⟩ := hb.between hn lf he
    constructor
    · change below B.2.height (c₀ f) ≤ _
      rw [← hc _ lf]
      exact le_of_not_gt (mt (hr.cut t (c f)).mpr hf.not_gt)
    · rcases z with u|e
      · exact (R.2 t).isLt
      · obtain ⟨le',li,h⟩ := destination (e:=e) hs hv hg hi
        change _ < below B.2.height (c₀ e)
        rw [← hc _ le']
        exact (hr.cut ..).mp ((ha li).trans h)

theorem height_le {g : Height m} {i j : Fin m} (h : priority g i ≤ priority g j) : g i ≤ g j :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt (fun q => q.1.le)

end WLMI.Bands
end

/-! # Splitting a sorted adjacency list at an interval boundary -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I J : Finset (Node n)} {C : Height (n+n)}
variable (g : Scene S x y p q L b c G B c₀ R o)

theorem join {C : Height (n+n)} (k lo w : ℕ) :
    region k C (lo+w) w ∪ region k C lo w = region k C lo (2*w) := by
  ext v
  simp only [mem_union,mem_region]; omega

theorem halves {s : List (Node n)}
    (hl : s.Pairwise (fun u v => number k C v ≤ number k C u)) :
    seeds (region k C lo (2*w)) s =
    seeds (region k C (lo+w) w) s ++ seeds (region k C lo w) s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := List.pairwise_cons.mp hl
    have he := ih hs
    by_cases ht : z ∈ region k C (lo+w) w
    · have hm : z ∈ region k C lo (2*w) := by rw [← join]; exact mem_union_left _ ht
      have hn : z ∉ region k C lo w := by simp only [mem_region] at *; omega
      simpa only [seeds,List.filter_cons,decide_eq_true_eq,ht,hm,hn,ite_true,ite_false,List.map_cons,List.cons_append] using congrArg (ask z :: ·) he
    by_cases hg : z ∈ region k C lo w
    · have hn : seeds (region k C (lo+w) w) s = [] := by
        unfold seeds
        suffices s.filter (· ∈ region k C (lo+w) w) = [] by rw [this]; rfl
        apply List.filter_eq_nil_iff.mpr
        intro v hv
        have := hz v hv
        simp only [mem_region] at hg
        simp only [decide_eq_true_eq,mem_region]; omega
      rw [hn,List.nil_append] at he
      have hm : z ∈ region k C lo (2*w) := by rw [← join]; exact mem_union_right _ hg
      unfold seeds at hn
      simp only [seeds,List.filter_cons,decide_eq_true_eq,ht,hg,hm,ite_true,ite_false,hn,List.nil_append,
        List.map_cons]
      exact congrArg (ask z :: ·) he
    · have hn : z ∉ region k C lo (2*w) := by rw [← join]; simp [ht,hg]
      simpa only [seeds,List.filter_cons,decide_eq_true_eq,ht,hg,hn,ite_false] using he

include g

theorem Scene.seq (z : Node n) :
    (G z).Pairwise (fun u v => number k (level B c₀) v ≤ number k (level B c₀) u) := by
  suffices ∀ s : List (Node n), (∀ v ∈ s, v ∈ G z) → s.Pairwise (Desc c) →
      s.Pairwise (fun u v => number k (level B c₀) v ≤ number k (level B c₀) u) from
    this _ (fun _ h => h) (g.graph.order _)
  have alive {e} (he : col e ∈ G z) : L ≤ c e := by
    obtain ⟨f,r,_,_,_,hf⟩ := (g.graph.mem _ _).mp he
    rw [Sum.inr.inj r]; exact hf
  intro s h hp
  induction s with
  | nil => simp
  | cons u s ih =>
    obtain ⟨he,hp⟩ := List.pairwise_cons.mp hp
    have r : ∀ v ∈ s, v ∈ G z := fun v hv => h v (List.mem_cons_of_mem u hv)
    refine List.pairwise_cons.mpr ⟨fun v hv => ?_,ih r hp⟩
    have hu := h _ List.mem_cons_self
    have hv' := r _ hv
    obtain ⟨e,f,rfl,rfl,k⟩ := he _ hv
    apply below_mono
    rw [← g.held _ (alive hu),← g.held _ (alive hv')]
    exact height_le k

theorem Scene.divide (lo w : ℕ) :
    Divide G (region k (level B c₀) (lo+w) w) (region k (level B c₀) lo w) := by
  constructor
  · exact disjoint_left.mpr fun v h s => by simp only [mem_region] at h s; omega
  · intro z _; rw [join]; exact halves (g.seq z)
  · intro z hz
    unfold send seeds
    congr 1
    apply List.filter_congr
    intro v hv
    have hh := g.down hv
    simp only [mem_region] at hz
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,mem_union,mem_region]; omega

end WLMI.Bands
end

/-! # Short slices of the two arrays of pending coefficients -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I J : Finset (Node n)} {C : Height (n+n)}
variable (g : Scene S x y p q L b c G B c₀ R o)
open Delay (Vec)

def piece (A : Tab K k m) (R : Perm k) (j : ℕ) : Vec K m :=
  ((MM.inside k j).map (fun i => A (R.1 i))).getD 0

def slice (A : Tab K k m) (R : Perm k) (lo w : ℕ) : Tab K w m :=
  fun t => piece A R (lo+t.val)

def delta (B : Panel.Pack K n d k) (R : Perm k) (lo w : ℕ) (i : Fin n) :=
  Panel.mix (slice B.2.Q R lo w) (Panel.dots (slice B.2.P R lo w) (Panel.left B i))

def raw (B : Panel.Pack K n d k) (i : Fin n) : Vec K (d+k) :=
  Half.join (B.1.X i) (0 : Vec K k)
def target (k : ℕ) (u : Panel.Base K n d) (e : Fin (n+n)) : Vec K (d+k) :=
  Half.join (u.Y e) (0 : Vec K k)

def shift (B : Panel.Pack K n d k) (R : Perm k) (lo w : ℕ) (i : Fin n) :=
  raw B i + delta B R lo w i

theorem delta_add (B : Panel.Pack K n d k) (R : Perm k) (lo u v : ℕ) (i : Fin n) :
    delta B R lo (u+v) i = delta B R lo u i + delta B R (lo+u) v i := by
  funext j
  simp only [delta,Panel.mix,Panel.dots,slice,Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp [add_assoc]

theorem delta_tiles (B : Panel.Pack K n d k) (R : Perm k) (lo w u : ℕ) (i : Fin n) :
    delta B R lo (w*u) i = ∑ t : Fin w, delta B R (lo+t.val*u) u i := by
  induction w with
  | zero => simp [delta,Panel.mix,funext_iff]
  | succ w ih =>
    rw [Nat.succ_mul,delta_add,ih,Fin.sum_univ_castSucc]
    simp

theorem sums {f : ℕ → K} {u : Fin k → K} (g : Ordering.Correct R)
    (hz : ∀ j ≥ k, f j = 0) (he : ∀ t, f (R.2 t).val = u t)
    (hw : ∀ t, u t ≠ 0 → lo ≤ (R.2 t).val ∧ (R.2 t).val < lo+w) :
    ∑ i : Fin w, f (lo+i.val) = ∑ t, u t := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (lo+j)) w,
    ← Nat.add_sub_cancel_left lo w,← sum_Ico_eq_sum_range]
  let I := Ico lo (lo+w) ∪ range k
  have a : ∑ j ∈ Ico lo (lo+w), f j = ∑ j ∈ I, f j := by
    apply sum_subset subset_union_left
    intro j hj hn
    by_cases h : j < k
    · have ha := hw (R.1 ⟨j,h⟩)
      rw [← he,g.pos] at ha
      exact not_ne_iff.mp fun hf => hn (mem_Ico.mpr (ha hf))
    · exact hz _ (le_of_not_gt h)
  rw [a]
  symm
  apply sum_of_injOn (fun t => (R.2 t).val)
  · intro i _ j _ e
    have ha := congrArg R.1 (Fin.ext e : R.2 i = R.2 j)
    simpa [g.atIndex] using ha
  · exact fun t _ => mem_union_right _ (mem_range.mpr (R.2 t).isLt)
  · intro j _ hn; apply hz
    by_contra! h
    exact hn ⟨R.1 ⟨j,h⟩,mem_univ _,by simp [g.pos]⟩
  · exact fun i _ => (he i).symm

include g
theorem Scene.static (he : L ≤ c e) : Panel.right B e = target k B.1 e := by
  have ha : Panel.sparse B.1.1 B.2.rows e = (0 : Vec K k) := by
    funext t
    have ne : (B.2.rows t).bind B.1.1 ≠ some e := by
      cases B.2.rows t with
      | none => simp
      | some u => exact g.zero he u
    exact ite_eq_right ne
  rw [Panel.right,ha]; rfl

theorem Scene.piece_ok (hi : home S L y q b c z = some i)
    (he : L ≤ c e) (hx : x i = p e)
    (hz : z ∈ region k (level B c₀) lo w) (hc : col e ∈ region k (level B c₀) lo w) :
    shift B R lo w i ⬝ᵥ target k B.1 e = S.1.1 i e := by
  rw [← g.exact,Panel.value,Far.spike,ite_eq_right (g.zero he i),zero_add,
    shift,add_dotProduct]
  have a : raw B i ⬝ᵥ target k B.1 e = B.1.X i ⬝ᵥ B.1.Y e := by
    rw [raw,target,Half.join_dot,dotProduct_zero,add_zero]
  rw [a,← g.static he]
  congr 1
  rw [delta,dotProduct_comm,Panel.mix_dot]
  let F := fun j => (Panel.left B i ⬝ᵥ piece B.2.P R j) * (Panel.right B e ⬝ᵥ piece B.2.Q R j)
  apply sums (f:=F) (w:=w) (lo:=lo) g.sorted.ok
  · intro j hj; simp [F,piece,MM.inside,hj.not_gt]
  · intro t; simp [F,piece,MM.inside,g.sorted.ok.atIndex,Panel.U,Panel.V,Panel.dots]
  · intro t hn
    have r := g.range hi he hx hn
    exact ⟨(mem_region.mp hc).1.trans r.1,r.2.trans (mem_region.mp hz).2⟩

end WLMI.Bands
end

/-! # Direct transformation for a single leaf query -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
open Delay (Vec)
open WLMI.Flag (Alphabet)
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {a₁ a₂ a₃ τ u₀ b₀ M : ℕ}

abbrev Page (K : Type) (n d k : ℕ) := Board n × Panel.Pack K n d k × Layout n k
abbrev Page.gates (P : Page K n d k) := P.1
abbrev Page.box (P : Page K n d k) := P.2.1
abbrev Page.sorting (P : Page K n d k) := P.2.2.1
abbrev Page.group (P : Page K n d k) := P.2.2.2

def takeRow (hn : 0 < n) (P : Page K n d k) (z : Node n) :=
  (source P.gates z).getD ⟨0,hn⟩

def query (hn : 0 < n) (P : Page K n d k) (lo w : ℕ) (z : Node n) :=
  shift P.box P.sorting lo w (takeRow hn P z)

def takeCode (hn : 0 < n) : Build K (fun u : Page K n d k × Node n =>
    takeRow hn u.1 u.2) 200 :=
  (getD ((pair (atom .fst).proj₁ (atom .snd)).seq sourceCode)
    (atom (.index ⟨0,hn⟩))).limit (by decide)

def sliceCode (w : ℕ) : Build K (fun z : Tab K k m × Perm k × ℕ =>
    slice z.1 z.2.1 z.2.2 w) (200*(w+1)*(m+1)) := by
  apply Build.limit
  · unfold slice piece
    apply table; apply getD
    · apply mapO
        (g:=fun (z : (Tab K k m × Perm k × ℕ) × Fin w) i => z.1.1 (z.1.2.1.1 i))
      · exact (nadd (atom .fst).proj₂.proj₂ ((atom .snd).seq (atom .val))).seq (atom (.inside k))
      · scalar
    · exact Half.zeros
  · apply le_trans (b:=1+w*(100+5*m))
    · apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega
    · ring_nf; omega

def sliceC (w : ℕ) {f : X → Tab K k m} {g : X → Perm k} {u : X → ℕ}
    (a : Build K f a₁) (b : Build K g a₂) (c : Build K u a₃) :
    Build K (fun z => slice (f z) (g z) (u z) w)
      (a₁+(a₂+a₃+1)+1+200*(w+1)*(m+1)) :=
  (a.pair (b.pair c)).seq (sliceCode w)

def rawCode : Build K (fun z : Panel.Pack K n d k × Fin n => raw z.1 z.2) (200*(d+k+1)) := by
  apply Build.limit
  · unfold raw Panel.Base.X
    apply Half.combine
    · scalar
    · exact Half.zeros
  · omega

def targetCode : Build K (fun z : Panel.Base K n d × Fin (n+n) =>
    target k z.1 z.2) (200*(d+k+1)) := by
  apply Build.limit
  · unfold target Panel.Base.Y
    apply Half.combine
    · scalar
    · exact Half.zeros
  · omega

def shiftCode (lo w : ℕ) : Build K (fun z : Page K n d k × Fin n =>
    shift z.1.box z.1.sorting lo w z.2) (2000*(w+1)*(d+k+1)) := by
  apply Build.limit
  · unfold shift delta Page.box Page.sorting Panel.Box.P Panel.Box.Q
    apply Panel.plusC
    · exact (pair (atom .fst).proj₂.proj₁ (atom .snd)).seq rawCode
    · apply Panel.mixC
      · apply sliceC w _ _ (natural lo) <;> scalar
      · apply Panel.dotsC
        · apply sliceC w _ _ (natural lo) <;> scalar
        · exact (pair (atom .fst).proj₂.proj₁ (atom .snd)).seq Panel.leftCode
  · ring_nf; omega

def queryCode (hn : 0 < n) (lo w : ℕ) : Build K (fun z : Page K n d k × Node n =>
    query hn z.1 lo w z.2) (3000*(w+1)*(d+k+1)) :=
  ((pair (atom .fst) (takeCode hn)).seq (shiftCode lo w)).limit (by ring_nf; omega)

end WLMI.Bands
end
