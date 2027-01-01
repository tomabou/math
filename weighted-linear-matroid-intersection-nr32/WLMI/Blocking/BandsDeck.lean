import WLMI.Blocking.BandsLeaf

/-! # Two rectangular products for each tile of a crossing -/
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
variable {u₁ χ : ℕ}

structure Tile (K : Type) [Field K] [DecidableEq K] (l d k m u χ : ℕ) where
  fits : u ≤ m
  pos : 0 < m
  first : Weave.Product K l m (d+k) u (χ*(m*(d+k)))
  second : Weave.Product K l m u (d+k) (χ*(m*(d+k)))

abbrev Block (K : Type) (n d k l m : ℕ) :=
  Alphabet K l × Page K n d k × (Fin m → Node n)
abbrev Place (K : Type) (n d k l m : ℕ) := Block K n d k l m × ℕ

def inputs (hn : 0 < n) (z : Block K n d k l m) : Tab K m (d+k) :=
  fun t => Panel.left z.2.1.box (takeRow hn z.2.1 (z.2.2 t))

def projected (hn : 0 < n) (z : Block K n d k l m) : Tab K m (d+k) :=
  fun t => raw z.2.1.box (takeRow hn z.2.1 (z.2.2 t))

variable (hn : 0 < n) (W : Tile K l d k m u₁ χ)

def first (z : Place K n d k l m) :=
  W.first.call (z.1.1,inputs hn z.1,Panel.trans (slice z.1.2.1.box.2.P z.1.2.1.sorting z.2 u₁))

def portion (z : Place K n d k l m) :=
  W.second.call (z.1.1,first hn W z,slice z.1.2.1.box.2.Q z.1.2.1.sorting z.2 u₁)

theorem portion_ok (α : Weave.Good K l) (P : Page K n d k) (f : Fin m → Node n)
    (lo : ℕ) (t : Fin m) :
    portion hn W ((α.val,P,f),lo) t =
      delta P.box P.sorting lo u₁ (takeRow hn P (f t)) := by
  unfold portion first
  dsimp only
  rw [W.first.ok α,W.second.ok α]; rfl

def inputsCode : Build K (inputs (K:=K) (d:=d) (k:=k) (l:=l) (m:=m) hn)
    (1000*(m+1)*(d+k+1)) := by
  apply Build.limit
  · unfold inputs
    apply table
    apply Build.seq (q:=Panel.leftCode)
      (f:=fun z : Block K n d k l m × Fin m =>
        (z.1.2.1.box,takeRow hn z.1.2.1 (z.1.2.2 z.2)))
    apply pair
    · unfold Page.box; scalar
    · exact (pair (atom .fst).proj₂.proj₁
        (Build.read (atom .fst).proj₂.proj₂ (atom .snd))).seq (takeCode hn)
  · ring_nf; omega

def projectedCode : Build K (projected (K:=K) (d:=d) (k:=k) (l:=l) (m:=m) hn)
    (1000*(m+1)*(d+k+1)) := by
  apply Build.limit
  · unfold projected
    apply table
    apply Build.seq (q:=rawCode)
      (f:=fun z : Block K n d k l m × Fin m =>
        (z.1.2.1.box,takeRow hn z.1.2.1 (z.1.2.2 z.2)))
    apply pair
    · unfold Page.box; scalar
    · exact (pair (atom .fst).proj₂.proj₁
        (Build.read (atom .fst).proj₂.proj₂ (atom .snd))).seq (takeCode hn)
  · ring_nf; omega

def firstCode : Build K (first hn W)
    (2000*(m+1)*(d+k+1)+χ*(m*(d+k))) := by
  apply Build.limit
  · unfold first Page.box Page.sorting Panel.Box.P
    apply Build.seq (q:=W.first.code)
      (f:=fun z : Place K n d k l m => (z.1.1,inputs hn z.1,
        Panel.trans (slice z.1.2.1.2.1.2.2.2.1 z.1.2.1.2.2.1 z.2 u₁)))
    apply pair (atom .fst).proj₁
    apply pair ((atom .fst).seq (inputsCode hn))
    apply Build.seq (q:=Panel.transCode)
      (f:=fun z : Place K n d k l m => slice z.1.2.1.2.1.2.2.2.1 z.1.2.1.2.2.1 z.2 u₁)
    apply sliceC <;> scalar
  · have f := Nat.mul_le_mul_right (d+k+1) W.fits
    ring_nf at f ⊢; omega

def tileFee (m d k χ : ℕ) := 3000*(m+1)*(d+k+1)+2*(χ*(m*(d+k)))
def portionCode : Build K (portion hn W) (tileFee m d k χ) := by
  apply Build.limit
  · unfold portion Page.box Page.sorting Panel.Box.Q
    apply Build.seq (q:=W.second.code)
      (f:=fun z : Place K n d k l m => (z.1.1,first hn W z,
        slice z.1.2.1.2.1.2.2.2.2 z.1.2.1.2.2.1 z.2 u₁))
    apply pair (atom .fst).proj₁
    apply pair (firstCode hn W)
    apply sliceC <;> scalar
  · have f := Nat.mul_le_mul_right (d+k+1) W.fits
    unfold tileFee
    ring_nf at f ⊢; omega

end WLMI.Bands
end

/-! # Batching variable-width crossings, charged by the number of rows -/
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
variable {u₁ χ : ℕ}

variable (hn : 0 < n) (W : Tile K l d k m u₁ χ)

def parts (lo M : ℕ) (z : Block K n d k l m) : Fin M → Tab K m (d+k) :=
  fun i => portion hn W (z,lo+i.val*u₁)

def reduce (A : Tab K m d) (B : Fin M → Tab K m d) : Tab K m d :=
  fun i j => A i j + ∑ t, B t i j

def group (lo M : ℕ) (z : Block K n d k l m) :=
  reduce (projected hn z) (parts hn W lo M z)

theorem group_ok (α : Weave.Good K l) (P : Page K n d k) (f : Fin m → Node n)
    (lo M : ℕ) :
    group hn W lo M (α.val,P,f) = query hn P lo (M*u₁) ∘ f := by
  funext i j
  simp only [group,reduce,projected,parts,portion_ok,comp_apply,query,shift,
    Pi.add_apply,delta_tiles,Finset.sum_apply]

def partsCode (lo M : ℕ) : Build K (parts hn W lo M) (1+M*(100+tileFee m d k χ)) := by
  apply Build.limit
  · unfold parts
    apply table
    apply Build.seq (q:=portionCode hn W)
      (f:=fun z : Block K n d k l m × Fin M => (z.1,lo+z.2.val*u₁))
    exact pair (atom .fst) (nadd (natural lo)
        ((pair ((atom .snd).seq (atom .val)) (natural u₁)).seq (atom .nmul)))
  · ring_nf; omega

def reduceCode : Build K (fun z : Tab K m d × (Fin M → Tab K m d) => reduce z.1 z.2)
    (200*(m+1)*(d+1)*(M+1)) := by
  apply Build.limit
  · unfold reduce
    apply table; apply table; apply kadd
    · scalar
    · apply MM.sigma; scalar
  · ring_nf; omega

def rowFee (d k M χ : ℕ) := 20000*(d+k+1)*(M+1)*(χ+1)
def groupCode (lo M : ℕ) : Build K (group hn W lo M) (m*rowFee d k M χ) := by
  apply Build.limit
  · exact (pair (projectedCode hn) (partsCode hn W lo M)).seq (reduceCode (n:=n))
  · unfold tileFee rowFee
    have e : 1 ≤ m := W.pos
    have e' := Nat.mul_le_mul e (le_refl ((d+k+1)*(M+1)))
    ring_nf at e' ⊢; omega

end WLMI.Bands
end

/-! # Locating a band inside one price class -/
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

def higher (p : Wt (n+n)) (C : Height (n+n)) (v : ℝ) (a : ℕ) (e : Fin (n+n)) :=
  decide (v < p e) || (decide (v = p e) && decide (a ≤ C e))

theorem higher_iff {v : ℝ} :
    higher p C v w e = true ↔ v < p e ∨ v = p e ∧ w ≤ C e := by
  simp only [higher,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def bound (h : ℕ) (o : Perm (n+n)) (p : Wt (n+n)) (C : Height (n+n))
    (v : ℝ) (a : ℕ) := Bisect.lower (fun i => higher p C v a (o.1 i)) h

def limits (h : ℕ) (o : Perm (n+n)) (p : Wt (n+n)) (C : Height (n+n))
    (v : ℝ) (lo w : ℕ) := (bound h o p C v (lo+w),bound h o p C v lo)

section
include g
theorem Scene.higher_mono (v : ℝ) (u : ℕ) :
    ∀ i j, i ≤ j → higher p (level B c₀) v u (o.1 j) → higher p (level B c₀) v u (o.1 i) := by
  intro i j hij hj
  have a := g.ranked.sorted (o.1 i) (o.1 j) trivial trivial (by rwa [g.ranked.ok.pos,g.ranked.ok.pos])
  rw [rank_le] at a
  rw [higher_iff] at hj ⊢
  rcases a with ha|⟨he,hb⟩
  · exact .inl ((hj.elim le_of_lt (fun k => k.1.le)).trans_lt ha)
  rw [he] at hj
  exact hj.imp_right (fun h => ⟨h.1,h.2.trans (below_mono _ (height_le hb))⟩)

theorem Scene.bound (hh : n+n ≤ 2^h) (v : ℝ) (u : ℕ) :
    Bands.bound h o p (level B c₀) v u ≤ n+n ∧
    ∀ e, (o.2 e).val < Bands.bound h o p (level B c₀) v u ↔
      v < p e ∨ v = p e ∧ u ≤ level B c₀ e := by
  let P := fun j => higher p (level B c₀) v u (o.1 j) = true
  have he := Bisect.count_iff P (g.higher_mono v u)
  have hu : #(univ.filter P) ≤ n+n := (card_le_univ _).trans (le_of_eq (Fintype.card_fin _))
  rw [Bands.bound,Bisect.lower_ok hu he hh]
  refine ⟨hu,fun j => ?_⟩
  rw [← he]
  unfold P
  rw [g.ranked.ok.atIndex,higher_iff]

theorem Scene.interval (hh : n+n ≤ 2^h) (v : ℝ) (lo w : ℕ) (e : Fin (n+n)) :
    let a := limits h o p (level B c₀) v lo w
    a.1 ≤ (o.2 e).val ∧ (o.2 e).val < a.2 ↔
      v = p e ∧ col e ∈ region k (level B c₀) lo w := by
  dsimp only [limits]
  rw [← not_lt,(g.bound hh v (lo+w)).2,(g.bound hh v lo).2,mem_region]
  change _ ↔ v = p e ∧ lo ≤ level B c₀ e ∧ level B c₀ e < lo+w
  rcases lt_trichotomy v (p e) with h|h|h
  · simp [h,h.ne]
  · simp [h]; tauto
  · simp [h.not_gt,h.ne']

end

open Model Model.Build
variable [DecidableEq K]

abbrev BoundIn (n : ℕ) := Perm (n+n) × Wt (n+n) × Height (n+n) × ℝ

def boundCode (h a : ℕ) : Build K (fun z : BoundIn n =>
    bound h z.1 z.2.1 z.2.2.1 z.2.2.2 a) (500*(h+1)) := by
  apply Build.limit
  · apply Bisect.code (F:=fun z : BoundIn n => fun i =>
      higher z.2.1 z.2.2.1 z.2.2.2 a (z.1.1 i))
    unfold higher; chrom; exact natural a
  · norm_num; ring_nf; omega

def limitsCode (h lo w : ℕ) : Build K (fun z : BoundIn n =>
    limits h z.1 z.2.1 z.2.2.1 z.2.2.2 lo w) (1200*(h+1)) :=
  (pair (boundCode h (lo+w)) (boundCode h lo)).limit (by omega)

end WLMI.Bands
end

/-! # The target vectors represented by the tree of partial sums -/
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
open LV
variable [DecidableEq K] {hn : 0 < n} {s r₀ : ℕ} {P : Page K n d k}
  (F : Ribbon.Forest K (n+n) h)

def data (k L : ℕ) (A : Panel.Base K n d) (c : Height (n+n)) : Tab K (d+k) (n+n) :=
  fun j e => if L ≤ c e then target k A e j else 0

def active (M : Tab K (d+k) (n+n)) (E : Finset (Node n)) : Tab K (d+k) (n+n) :=
  fun j e => if col e ∈ E then 0 else M j e

theorem active_empty (M : Tab K (d+k) (n+n)) : active M ∅ = M := by
  funext i e; simp [active]

theorem active_row (M : Tab K (d+k) (n+n)) (E : Finset (Node n)) (i : Fin n) :
    active M (insert (row i) E) = active M E := by
  funext j e; simp [active,row,col]

theorem active_col (M : Tab K (d+k) (n+n)) (E : Finset (Node n)) (e : Fin (n+n)) :
    active M (insert (col e) E) = Ribbon.cut (active M E) e := by
  funext j f; by_cases h : f = e <;> simp [active,col,Ribbon.cut,h]

def read (P : Page K n d k) (o : Perm (n+n)) (X : Ribbon.Index F (d+k) l)
    (r : Vec K (d+k)) (lo w : ℕ) (i : Fin n) :=
  let a := limits h o P.gates.1.cost P.group (P.gates.1.x i) lo w
  Ribbon.findIn F o X r a.1 a.2

def probe (P : Page K n d k) (o : Perm (n+n)) (X : Ribbon.Index F (d+k) l)
    (lo w : ℕ) (z : Node n) (r : Vec K (d+k)) :=
  (source P.gates z).bind fun i => (read F P o X r lo w i).map col

def sheet (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n)) (L : ℕ)
    (a b : Height n) (c : Height (n+n)) (B : Panel.Pack K n d k) (c₀ : Height (n+n)) (R : Perm k) :
    Page K n d k :=
  (board S x y a b c p q L,B,R,level B c₀)

def image (F : Ribbon.Forest K (n+n) h) (P : Page K n d k) (o : Perm (n+n))
    (L : ℕ) (u : Bits (n+n) l) (E : Finset (Node n)) :=
  Ribbon.load F u o (active (data k L P.box.1 P.gates.1.c) E)

theorem val_iff (E : Finset (Node n)) {v : Vec K (d+k)} :
    Ribbon.value (active (data k L B.1 c) E) v e ≠ 0 ↔
      col e ∉ E ∧ L ≤ c e ∧ v ⬝ᵥ target k B.1 e ≠ 0 := by
  by_cases he : col e ∈ E
  · simp [Ribbon.value,active,he]
  by_cases hl : L ≤ c e
  · simp [Ribbon.value,active,data,he,hl,dotProduct]
  · simp [Ribbon.value,active,data,he,hl]

include g

theorem Scene.test (hh : n+n ≤ 2^h) (lo w s r : ℕ)
    (sub : region k (level B c₀) lo w ⊆ region k (level B c₀) s r)
    (hz : z ∈ region k (level B c₀) s r) (hi : home S L y q b c z = some i) (e : Fin (n+n)) :
    let I := region k (level B c₀) lo w
    let t := limits h o p (level B c₀) (x i) lo w
    let v := shift B R s r i
    Ribbon.InRange o (Ribbon.value (active (data k L B.1 c) (I \ A)) v) t.1 t.2 e ↔
      Eligible S x p L c (home S L y q b c z) I A e := by
  have gg := g.interval hh (x i) lo w e
  dsimp only at gg ⊢
  rw [Ribbon.InRange,← and_assoc,gg,val_iff (B:=B),mem_sdiff]
  constructor
  · rintro ⟨⟨he,h'⟩,hn,ha,hne⟩
    rw [g.piece_ok hi ha he hz (sub h')] at hne
    exact ⟨⟨i,hi,⟨hne,he⟩,ha⟩,h',by_contra fun h => hn ⟨h',h⟩⟩
  · rintro ⟨⟨u,hu,⟨d,h⟩,ha⟩,h',he⟩
    have := Option.some.inj (hu.symm.trans hi)
    subst u
    rw [g.piece_ok hi ha h hz (sub h')]
    exact ⟨⟨h,h'⟩,fun w => w.2 he,ha,d⟩

end WLMI.Bands
end

/-! # Correct answer to a fixed probe with arbitrary earlier erasures -/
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
open LV
variable [DecidableEq K] {hn : 0 < n} {s r₀ : ℕ} {P : Page K n d k}
  (F : Ribbon.Forest K (n+n) h)

include g

theorem Scene.selected {P' : Fin (n+n) → Prop} {u : Option (Fin (n+n))}
    (he : ∀ e, P' e ↔ Eligible S x p L c (home S L y q b c z) I A e)
    (hg : Sketch.Best o.2 P' u) :
    u.map col = (front G I A z).map Prod.snd := by
  cases u with
  | none =>
    have ht : front G I A z = none := (none_iff g.graph).mpr (fun e h => hg e ((he e).mpr h))
    rw [ht]; rfl
  | some e =>
    have hf := (he e).mp hg.1
    suffices front G I A z = some (ask (col e)) by rw [this]; rfl
    apply fr_best g.graph hf
    intro f h
    have hrs := g.ranked.restrict (P':=fun e => L ≤ c e) (w':=p) (h':=c)
      (fun e h => ⟨trivial,rfl,g.held e h⟩)
    obtain ⟨⟨i,hi,⟨_,pi⟩,he'⟩,_⟩ := hf
    have hle := hg.2 _ ((he f).mpr h)
    obtain ⟨⟨j,hj,⟨_,pj⟩,hf'⟩,_⟩ := h
    have := Option.some.inj (hj.symm.trans hi)
    subst j
    have hr := rank_le.mp (hrs.sorted e f he' hf' hle)
    rw [← pi,← pj] at hr
    exact (hr.resolve_left (lt_irrefl _)).2

theorem Scene.probed (hh : n+n ≤ 2^h) (hn : 0 < n) (lo w s r : ℕ)
    (sub : region k (level B c₀) lo w ⊆ region k (level B c₀) s r)
    (hz : z ∈ region k (level B c₀) s r) :
    let I := region k (level B c₀) lo w
    let P := sheet S x y p q L a b c B c₀ R
    Likely (fun u : Bits (n+n) l =>
      probe F P o (image F P o L u (I \ A)) lo w z (query hn P s r z) =
        (front G I A z).map Prod.snd) (n+n) := by
  let I := region k (level B c₀) lo w
  let P := sheet S x y p q L a b c B c₀ R
  have he : source P.gates z = home S L y q b c z := source_ok z
  change Likely (fun u : Bits (n+n) l => probe F P o (image F P o L u (I \ A))
      lo w z (query hn P s r z) = (front G I A z).map Prod.snd) _
  cases hs : home S L y q b c z with
  | none =>
    apply certain
    intro u
    rw [probe,he,hs,no_source g.graph hs]; rfl
  | some i =>
    let v := shift B R s r i
    let M := active (data k L B.1 c) (I \ A)
    have hv : query hn P s r z = v := by rw [query,takeRow,he,hs]; rfl
    apply (Ribbon.findIn_ok (l:=l) F hh g.ranked.ok M v
      (Bands.bound h o p (level B c₀) (x i) (lo+w)) (g.bound hh (x i) lo).1).map
    intro u hu
    rw [probe,he,hs,hv]
    exact g.selected (g.test hh lo w s r sub hz hs) hu

end WLMI.Bands
end

/-! # Persistent sets of available vertices for each independent pipeline stage -/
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
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {hn : 0 < n} {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}

structure Rack (K : Type) [Field K] [DecidableEq K] (n h : ℕ) where
  row : Buffer.Store K Bool n (100*(h+1)*n) (100*(h+1))
  col : Buffer.Store K Bool (n+n) (100*(h+1)*(n+n)) (100*(h+1))
  tree : Ribbon.Forest K (n+n) h

def rack (hn : 0 < n) (hh : n+n ≤ 2^h) : Rack K n h :=
  ⟨Buffer.balanced h hn (by omega),Buffer.balanced h (by omega) hh,SumTree.balanced h (by omega) hh⟩

variable (J : Rack K n h)
abbrev Lamps := J.row.Data × J.col.Data
abbrev Cache (d k l : ℕ) := Perm (n+n) × Ribbon.Index J.tree (d+k) l × Lamps J
abbrev Deck (d k l : ℕ) := Alphabet K l × Page K n d k × Cache J d k l

def lamps (E : Finset (Node n)) : Lamps J :=
  (J.row.load (fun i => decide (row i ∉ E)),J.col.load (fun e => decide (col e ∉ E)))

def lamp (u : Lamps J) : Node n → Bool := Sum.elim (J.row.get u.1) (J.col.get u.2)
def mark (u : Lamps J) : Node n → Lamps J :=
  Sum.elim (fun i => (J.row.set u.1 i false,u.2)) (fun e => (u.1,J.col.set u.2 e false))

def erase (X : Cache J d k l) (z : Node n) : Cache J d k l :=
  (X.1,Sum.elim (fun _ => X.2.1) (Ribbon.erase J.tree X.1 X.2.1) z,mark J X.2.2 z)

def zap (u : Deck J d k l) (z : Node n) : Deck J d k l :=
  (u.1,u.2.1,erase J u.2.2 z)

def deck (α : Alphabet K l) (P : Page K n d k) (o : Perm (n+n)) (L : ℕ)
    (u : Bits (n+n) l) (E : Finset (Node n)) : Deck J d k l :=
  (α,P,o,image J.tree P o L u E,lamps J E)

theorem lamp_ok (E : Finset (Node n)) (z : Node n) :
    lamp J (lamps J E) z = decide (z ∉ E) := by
  cases z <;> simp [lamp,lamps,J.row.read,J.col.read,col,row]

theorem mark_ok (E : Finset (Node n)) (z : Node n) :
    mark J (lamps J E) z = lamps J (insert z E) := by
  rcases z with i|e
  · simp only [mark,lamps,Sum.elim_inl,J.row.write]
    apply Prod.ext
    · dsimp only; congr 1; funext j; by_cases hj : j = i <;> simp [hj,row]
    · dsimp only; congr 1; funext j; simp [col]
  · simp only [mark,lamps,Sum.elim_inr,J.col.write]
    apply Prod.ext
    · dsimp only; congr 1; funext j; simp [row]
    · dsimp only; congr 1; funext j; by_cases hj : j = e <;> simp [hj,col]

theorem zap_ok (ho : Ordering.Correct o) (α : Alphabet K l) (u : Bits (n+n) l) (E : Finset (Node n))
    (z : Node n) :
    zap J (deck J α P o L u E) z = deck J α P o L u (insert z E) := by
  simp only [zap,deck,erase,mark_ok,image]
  rcases z with i|e
  · rw [active_row]; rfl
  · rw [active_col,← Ribbon.erase_ok J.tree _ ho]; rfl

theorem diff_erase {V : Type} [DecidableEq V] {I A : Finset V} {z : V}
    (h : A ⊆ I) (hz : z ∈ A) : I \ A.erase z = insert z (I \ A) := by
  have hi := h hz
  ext w; by_cases hw : w = z <;> simp [hw,hi]

end WLMI.Bands
end
