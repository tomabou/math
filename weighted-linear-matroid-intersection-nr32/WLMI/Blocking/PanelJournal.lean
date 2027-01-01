import WLMI.Blocking.PanelSpace
import WLMI.Tensors.ProductInterface

/-! # Merging a block, even when a row appears more than once -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
variable {w : Base K n d} {z : Box K n d k} {B : Pack K n d k}

variable {s : ℕ} {M : Lab k n}

theorem not_found (h : locate M i = none) (t : Fin k) : M t ≠ some i := by
  intro he
  let g := fun j => if M j = some i then some ((0 : Key),j) else none
  obtain ⟨v,hv,_⟩ := scan_le (f:=g) (i:=t) (z:=(0,t)) (by simp [g,he])
  change (scan g).map Prod.snd = none at h
  rw [hv] at h; contradiction

def select (M : Lab k n) (i : Fin n) : Vec K k :=
  fun t => if locate M i = some t then 1 else 0

def remove (M : Lab k n) (w : Base K n d) : Lab n (n+n) :=
  fun i => if locate M i = none then w.1 i else none

theorem spike_split (M : Lab k n) (w : Base K n d) (i : Fin n) (e : Fin (n+n)) :
    (Far.spike (remove M w) i e : K) + select M i ⬝ᵥ sparse w.1 M e = Far.spike w.1 i e := by
  cases hx : locate M i with
  | none => simp [Far.spike,remove,dotProduct,select,hx]
  | some t =>
    have hu : select M i = (unitCol t : Vec K k) := by
      funext r; simp [select,unitCol,hx,eq_comm]
    rw [hu,dotProduct_comm,unit_dot]
    simp [Far.spike,remove,hx,sparse,locate_mem hx]

def combine (B : Pack K n d k) (s : ℕ) (P : Tab K n k) (Q : Tab K (n+n) k) :
    Base K n d :=
  (remove B.2.rows B.1,
    fun i => extend (B.1.X i) s (Half.join (P i) (select B.2.rows i)),
    fun e => extend (B.1.Y e) s (Half.join (Q e) (sparse B.1.1 B.2.rows e)))

def save (B : Pack K n d k) (s : ℕ) := combine B s (U B) (V B)

theorem save_ok (hb : Tracks B m S x a c p L T) (hs : Space B.1 s) (hd : s+(k+k) ≤ d) :
    Stored (save B s) S ∧ Space (save B s) (s+(k+k)) := by
  refine ⟨⟨?_,?_⟩,fun i => extend_quiet (hs.1 i) _, fun e => extend_quiet (hs.2 e) _⟩
  · intro i e
    rw [← hb.exact,value]
    unfold save combine
    dsimp only
    rw [extend_dot hd (hs.1 i) (hs.2 e),Half.join_dot,← spike_split B.2.rows B.1 i e]
    ring
  · intro i e he
    change (if locate B.2.rows i = none then B.1.1 i else none) = some e at he
    split at he
    · exact hb.keep he (not_found (by assumption))
    · contradiction

theorem Stored.fits (g : Stored w S) (hv : Valid D (partition K n) S)
    (hs : S.2.1 = partition K n) : Portal.Fits S w.2 := by
  refine ⟨hs,fun i e he => ?_⟩
  have hne : w.1 i ≠ some e := by
    intro hi
    obtain ⟨j,hj⟩ := hv.mate (g.keep hi)
    exact he (by rw [← show j = (untag e).1 from Chase.matched_slot hs hv hj]; exact hj)
  rw [g.form,Far.spike,ite_eq_right hne,zero_add]

def trans (A : Tab K m d) : Tab K d m := fun j i => A i j

open WLMI.Flag (Alphabet)
variable [DecidableEq K] {l τ : ℕ}

structure Press (K : Type) [Field K] [DecidableEq K] (l n d k τ : ℕ) where
  first : Weave.Product K l n (d+k) k τ
  second : Weave.Product K l (n+n) (d+k) k τ

def flush (H : Press K l n d k τ) (α : Alphabet K l) (B : Pack K n d k) (s : ℕ) :=
  combine B s (H.first.call (α,left B,trans B.2.P)) (H.second.call (α,right B,trans B.2.Q))

theorem flush_ok (H : Press K l n d k τ) (α : Weave.Good K l) (B : Pack K n d k) (s : ℕ) :
    flush H α.val B s = save B s := by
  rw [flush,H.first.ok α,H.second.ok α]; rfl

end WLMI.Panel
end

/-! # Compiling a block merge, including both changes of layout -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}

open WLMI.Flag (Alphabet)
variable {τ : ℕ}
def transCode : Build K (@trans K m d) (100*(m+1)*(d+1)) := by
  apply Build.limit
  · unfold trans; apply table; apply table; scalar
  · ring_nf; omega

def selectCode : Build K (fun z : Lab k n × Fin n => (select z.1 z.2 : Vec K k))
    (500*(k+1)) := by
  apply Build.limit
  · apply Build.seq (f:=fun z : Lab k n × Fin n => locate z.1 z.2)
      (g:=fun a t => if a = Option.some t then (1:K) else 0)
    · exact locateCode (atom .fst) (atom .snd)
    · apply table; chrom
  · norm_num; omega

def removeCode : Build K (fun z : Lab k n × Base K n d => remove z.1 z.2)
    (1000*(n+1)*(k+1)) := by
  apply Build.limit
  · unfold remove; apply table; chrom
  · norm_num; ring_nf; omega

abbrev Combine (K : Type) (n d k : ℕ) :=
  Pack K n d k × ℕ × Tab K n k × Tab K (n+n) k

def combineCode : Build K (fun z : Combine K n d k =>
    combine z.1 z.2.1 z.2.2.1 z.2.2.2)
    (6000*(n+1)*(d+k+1)) := by
  apply Build.limit
  · unfold combine Base.X Base.Y Box.rows
    apply pair
    · exact (pair (atom .fst).proj₂.proj₁ (atom .fst).proj₁).seq removeCode
    · apply pair
      · apply table
        apply Build.seq (q:=extendCode)
          (f:=fun z : Combine K n d k × Fin n =>
            (z.1.1.1.2.1 z.2,z.1.2.1,Half.join (z.1.2.2.1 z.2) (select z.1.1.2.1 z.2)))
        apply pair
        · scalar
        · apply pair
          · scalar
          · apply Half.combine
            · scalar
            · exact (pair (atom .fst).proj₁.proj₂.proj₁ (atom .snd)).seq selectCode
      · apply table
        apply Build.seq (q:=extendCode)
          (f:=fun z : Combine K n d k × Fin (n+n) =>
            (z.1.1.1.2.2 z.2,z.1.2.1,Half.join (z.1.2.2.2 z.2)
              (sparse z.1.1.1.1 z.1.1.2.1 z.2)))
        apply pair
        · scalar
        · apply pair
          · scalar
          · apply Half.combine
            · scalar
            · exact (pair (atom .fst).proj₁.proj₁.proj₁
                (pair (atom .fst).proj₁.proj₂.proj₁ (atom .snd))).seq sparseCode
  · ring_nf; omega

abbrev Flush (K : Type) (n d k l : ℕ) := Alphabet K l × Pack K n d k × ℕ

def flushFee (n d k τ : ℕ) := 10000*(n+k+1)*(d+k+1)+2*τ

def flushCode (H : Press K l n d k τ) :
    Build K (fun z : Flush K n d k l => flush H z.1 z.2.1 z.2.2) (flushFee n d k τ) := by
  apply Build.limit
  · apply Build.seq (q:=combineCode)
      (f:=fun z : Flush K n d k l => (z.2.1,z.2.2,
        H.first.call (z.1,Panel.left z.2.1,trans z.2.1.2.P),
        H.second.call (z.1,Panel.right z.2.1,trans z.2.1.2.Q)))
    apply pair (atom .snd).proj₁
    apply pair (atom .snd).proj₂
    apply pair
    · apply Build.seq (g:=H.first.call) (q:=H.first.code)
        (f:=fun z : Flush K n d k l => (z.1,Panel.left z.2.1,trans z.2.1.2.P))
      exact pair (atom .fst) (pair ((atom .snd).proj₁.seq (table (f:=Panel.left) leftCode))
        ((atom .snd).proj₁.proj₂.proj₂.proj₂.proj₁.seq transCode))
    · apply Build.seq (g:=H.second.call) (q:=H.second.code)
        (f:=fun z : Flush K n d k l => (z.1,Panel.right z.2.1,trans z.2.1.2.Q))
      exact pair (atom .fst) (pair ((atom .snd).proj₁.seq (table (f:=Panel.right) rightCode))
        ((atom .snd).proj₁.proj₂.proj₂.proj₂.proj₂.seq transCode))
  · unfold flushFee; ring_nf; omega

end WLMI.Panel
end

/-! # The final stack of a search gives a sequence of legal pivots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
variable {w : Base K n d} {z : Box K n d k} {B : Pack K n d k}

variable {st : Stack n (n+n)} {F : Frame K n (n+n)} {j₀ : Option (Fin n)}

inductive Path (p q : Wt (n+n)) (L T : ℕ) :
    Frame K n (n+n) → Stack n (n+n) → Prop
  | nil {F : Frame K n (n+n)} : Path p q L T F []
  | arc {S : Pair K n (n+n)} {x y : Wt n} {a b : Height n} {c : Height (n+n)}
      {i j : Fin n} {e : Fin (n+n)} {st : Stack n (n+n)}
      (g : Layer.Good S x y a b c p q T)
      (z : BestArc S x y b c p q i j e)
      (hl : L ≤ c e)
      (tail : Path p q L T (applyArc T (S,(x,y),a,b,c) i j e (st.head?.map fun l => l.2.1)) st) :
      Path p q L T (S,(x,y),a,b,c) ((i,j,e)::st)

theorem path (hv : Valid D (partition K n) S) (h : Layer.Good S x y a b c p q T)
    (s : Prefix S x y b c p q i st) (z : BestArc S x y b c p q i j e)
    (hj : S.2.2 j = none) (hl : L ≤ b j) :
    Path p q L T (S,(x,y),a,b,c) ((i,j,e)::st) := by
  induction st generalizing S y a b c i j e with
  | nil => exact .arc h z (hl.trans (h.rt z.right).le) .nil
  | cons g st ih =>
    rcases g with ⟨u,v,f⟩
    cases s with
    | @push _ _ m _ _ _ hm hg ss =>
      have he := (h.pair hm).2.2.1
      have hh := h.higher hm hg
      obtain ⟨h₁,h₂⟩ := h.chain z
      have hvj : v ≠ j := by rintro rfl; omega
      obtain ⟨hv',hc⟩ := hv.slide hm hj z.arc
      have hs' := ss.lift h z (v := v) (by omega) (by omega)
      have hh' := hg.preserve h z (by omega) (update S.1.2 i (some e))
        (update (update S.2.2 v none) j (some e))
      exact .arc h z (by omega) (ih hv' (h.slide z hv') hs' hh'
        (by simp [WLMI.slide,change,hvj]) (by rw [update_of_ne hvj]; change L ≤ b v; omega))

theorem part_pivot (hs : S.2.1 = partition K n) (g : Right S y q j e) :
    pivot S.2.1 j e = partition K n := by
  have hj : j = (untag e).1 := ((Chase.right_iff hs).mp g).1
  rw [hs]
  funext u f
  by_cases hu : u = j
  · subst u; simp [pivot,partition,hj]
  · have he : u ≠ (untag e).1 := by rwa [← hj]
    simp [pivot,partition,he,hj]

theorem part_keep (hs : S.2.1 = partition K n) (g : Right S y q j e) :
    (applyArc T (S,(x,y),a,b,c) i j e j₀).1.2.1 = partition K n := by
  cases j₀ <;> exact part_pivot hs g

theorem Tracks.advance (hb : Tracks B m S x a c p L T) (g : Layer.Good S x y a b c p q T)
    (ha : BestArc S x y b c p q i j e)
    (hl : 0 < L) (he : L ≤ c e) (ht : t.val = m) :
    Tracks (Panel.push B t i e (c e)) (m+1) (applyArc T (S,(x,y),a,b,c) i j e j₀).1 x
      (update a i T) (update c e 0) p L T := by
  cases j₀
  · exact hb.push g ha hl he ht (update S.2.2 j (some e))
  · next u => exact hb.push g ha hl he ht (update (update S.2.2 u none) j (some e))

theorem Path.live (ha : Path p q L T F st) (hl : 0 < L) :
    Survive L F.2.2.2.2 (rewind T st F).2.2.2.2 := by
  induction ha with
  | nil => exact Survive.refl _ _
  | arc g z he ta ih =>
    rw [rewind]
    exact (Survive.drop hl).trans ih

end WLMI.Panel
end

/-! # Removing the non-pivoting prefix of a blocking search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Chase
variable {z z' : Move n} {τ : Answer n} {u₀ t₀ d₀ : ℕ}

def startFrame (S : Pair K n (n+n)) (x y : Wt n) (τ : Answer n) :
    Frame K n (n+n) := (S,(x,y),τ.1)

def post (S : Pair K n (n+n)) (x y : Wt n) (T : ℕ) (τ : Answer n) :
    Work K n (n+n) := (rewind T τ.2.2 (startFrame S x y τ),τ.2.1,none)

theorem retiring (hr : Running D (partition K n) p q L T (work S x y z))
    (h : advance L T p q (work S x y z) = .inl (work S x y z'))
    (h₀ : inserted (work S x y z) L p q = 0) :
    Survive L z.1.1 z'.1.1 ∧ Survive L z.1.2.2 z'.1.2.2 := by
  rcases z with ⟨⟨a,b,c⟩,d,_|⟨i,st⟩⟩
  · cases g : root L S a <;> simp [advance,work,g] at h
    rw [← h.1]
    exact ⟨Survive.refl _ _,Survive.refl _ _⟩
  · have hd := Chase.clock hr
    cases l : chooseL L S x p c i with
    | none =>
      simp [work,advance,visit,l] at h
      rw [← h.1]
      exact ⟨Survive.drop hd,Survive.refl _ _⟩
    | some e =>
      cases r : chooseR L S y q b e with
      | none =>
        simp [work,advance,visit,l,r] at h
        rw [← h.1]
        exact ⟨Survive.refl _ _,Survive.drop hd⟩
      | some j =>
        cases v : S.2.2 j with
        | none => simp [inserted,work,l,r,v] at h₀
        | some f =>
          simp [work,advance,visit,l,r,v] at h
          rw [← h.1]
          exact ⟨Survive.refl _ _,Survive.refl _ _⟩

structure Outcome (D : Tab K n (n+n)) (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n))
    (L T : ℕ) (z : Move n) (u t : ℕ) (τ : Answer n) : Prop where
  le : t ≤ u
  rows : Survive L z.1.1 τ.1.1
  labels : Survive L z.1.2.2 τ.1.2.2
  path : Path p q L T (startFrame S x y τ) τ.2.2
  stop : τ.2.2 = [] → loop (advance L T p q) u (work S x y z) = some (startFrame S x y τ) ∧
     pivots L T p q u (work S x y z) = 0
  go : τ.2.2 ≠ [] →
    Running D (partition K n) p q L T (post S x y T τ) ∧
    remaining L (post S x y T τ) < u-t ∧
    loop (advance L T p q) u (work S x y z) =
      loop (advance L T p q) (u-t) (post S x y T τ) ∧
    pivots L T p q u (work S x y z) = τ.2.2.length + pivots L T p q (u-t) (post S x y T τ) ∧
    defect (post S x y T τ).1.1 + 1 = defect S

theorem outcome (hr : Running D (partition K n) p q L T (work S x y z))
    (h : Trip S x y p q L T z t₀ τ) (hu : remaining L (work S x y z) < u₀) :
    Outcome D S x y p q L T z u₀ t₀ τ := by
  induction h generalizing u₀ with
  | done hn =>
    cases u₀ with
    | zero => omega
    | succ u =>
      refine ⟨by omega,Survive.refl _ _,Survive.refl _ _,.nil,?_,by simp⟩
      intro _
      simp [loop,advance,hn,inserted,pivots,work,startFrame]
  | @hit a b c d i j st e l r g =>
    cases u₀ with
    | zero => omega
    | succ u =>
      obtain ⟨hh,hb⟩ := best l r
      have hp : Prefix S x y b c p q i st := hr.ready.1
      refine ⟨by omega,Survive.refl _ _,Survive.refl _ _,path hr.valid hr.good hp hh g hb,
        by simp,fun _ => ?_⟩
      have he : advance L T p q (work S x y ((a,b,c),d,some (i,st))) =
          .inl (post S x y T ((a,b,c),d,(i,j,e)::st)) := by
        simp [work,advance,visit,l,r,g,post,startFrame]
      have hi : inserted (work S x y ((a,b,c),d,some (i,st))) L p q = st.length+1 := by
        simp [work,inserted,l,r,g]
      have h₁ := hr.progress he
      have h₂ := h₁.less
      rw [Nat.add_sub_cancel]
      refine ⟨h₁.run,by omega,by rw [loop,he],by rw [pivots,he,hi]; rfl,?_⟩
      have hl : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (Chase.clock hr)
      have t := rewind_ok hr.valid hr.good hr.band hr.pos hl hr.top hp hh g
      have heq : (picked (post S x y T ((a,b,c),d,(i,j,e)::st)).1.1.1.2).card =
          (picked S.1.2).card+1 := t.card
      have hc := h₁.run.valid.common.1.card_le
      unfold defect; omega
  | @step z v t w he h₀ g ih =>
    cases u₀ with
    | zero => omega
    | succ u =>
      have h₁ := hr.progress he
      have h₂ := h₁.less
      have w' := ih h₁.run (u₀:=u) (by omega)
      obtain ⟨ha,hc⟩ := retiring hr he h₀
      refine ⟨Nat.succ_le_succ w'.le,ha.trans w'.rows,hc.trans w'.labels,w'.path,?_,?_⟩
      · intro h; rw [loop,he,pivots,h₀,zero_add,he]; exact w'.stop h
      · intro h; rw [Nat.succ_sub_succ,loop,he,pivots,h₀,zero_add,he]; exact w'.go h

end WLMI.Panel
end

/-! # Recording pivots until the next matrix multiplication -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}
variable {τ : ℕ} {F : Frame K n (n+n)} {st : Stack n (n+n)}
  {α : Weave.Good K l} {H : Press K l n d k τ}

abbrev Journal (K : Type) (n d k : ℕ) := Pack K n d k × ℕ × ℕ

abbrev Journal.B (v : Journal K n d k) := v.1
abbrev Journal.s (v : Journal K n d k) := v.2.1
abbrev Journal.count (v : Journal K n d k) := v.2.2
def span (v : Journal K n d k) := v.s+2*v.count

def tip (hk : 0 < k) (m : ℕ) : Fin k := (MM.inside k m).getD ⟨0,hk⟩
theorem tip_val (hk : 0 < k) (hm : m < k) : (tip hk m).val = m := by
  simp [tip,MM.inside,hm]

def entry (hk : 0 < k) (v : Journal K n d k) (i : Fin n) (e : Fin (n+n)) (h : ℕ) :
    Journal K n d k :=
  (Panel.push v.B (tip hk v.count) i e h,v.s,v.count+1)

def roll (H : Press K l n d k τ) (α : Alphabet K l) (v : Journal K n d k) : Journal K n d k :=
  if v.count = k then
    (Panel.empty k (flush H α v.B v.s),v.s+(k+k),0)
  else v

def put (H : Press K l n d k τ) (hk : 0 < k) (α : Alphabet K l) (v : Journal K n d k)
    (i : Fin n) (e : Fin (n+n)) (h : ℕ) :=
  roll H α (entry hk v i e h)

def revise (T : ℕ) (A : Portal.Header n) (g : Triple n (n+n)) (v : Option (Fin n)) :
    Portal.Header n :=
  let R := Sparse.changeInfo T (A.1,A.2.1,A.a,A.b) g.1 g.2.1 g.2.2 v
  (R.1,R.2.1,(R.2.2.1,R.2.2.2,update A.c g.2.2 0),A.cost)

def small (p : Wt (n+n)) (F : Frame K n (n+n)) := Portal.head (F,p)

theorem revise_ok (v : Option (Fin n)) :
    revise T (small p F) (i,j,e) v = small p (applyArc T F i j e v) := by
  cases v <;> rfl

structure Within (v : Journal K n d k) (F : Frame K n (n+n)) (p : Wt (n+n))
    (L T : ℕ) : Prop where
  len : v.count < k
  part : F.1.2.1 = partition K n
  room : Space v.B.1 v.s
  ready : Tracks v.B v.count F.1 F.2.1.1 F.2.2.1 F.2.2.2.2 p L T

variable {v₀ : Journal K n d k}

theorem Tracks.clear {B : Pack K n d k} (hb : Tracks B k S x a c p L T)
    (hr : Space B.1 m) (hd : m+(k+k) ≤ d) :
    Tracks (Panel.empty k (save B m)) 0 S x a c p L T := by
  obtain ⟨g,_⟩ := save_ok hb hr hd
  refine ⟨?_,fun _ _ => ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩,fun he _ => g.keep he,?_,?_⟩
  · funext i e; rw [g.form]
    have hu : U (Panel.empty k (save B m)) i = 0 := funext fun t =>
      by simp [U,dots,Panel.empty,Box.P]
    rw [value,hu,zero_dotProduct,add_zero]; rfl
  · intro i e hi
    change (if locate B.2.rows i = none then B.1.1 i else none) = Option.some e at hi
    split at hi
    · exact hb.off hi
    · contradiction
  · intro t i e he; simp [U,Panel.empty,dots,Box.P] at he

theorem Within.roll_ok (H : Press K l n d k τ) (α : Weave.Good K l) (hk : 0 < k)
    (hp : S.2.1 = partition K n) (hs : Space v₀.B.1 v₀.s)
    (hb : Tracks v₀.B v₀.count S x a c p L T) (hm : v₀.count ≤ k) (hd : span v₀ ≤ d) :
    Within (roll H α.val v₀) (S,(x,y),a,b,c) p L T := by
  unfold roll
  split
  · next he =>
    have b₁ : Tracks v₀.B k S x a c p L T := (congrArg (fun z => Tracks v₀.B z S x a c p L T) he).mp hb
    have h : v₀.s+(k+k) ≤ d := by unfold span at hd; omega
    rw [flush_ok H α]
    exact ⟨hk,hp,(save_ok b₁ hs h).2,b₁.clear hs h⟩
  · exact ⟨by omega,hp,hs,hb⟩

theorem Within.put_ok (H : Press K l n d k τ) (α : Weave.Good K l) (hk : 0 < k)
    (hv : Within v₀ (S,(x,y),a,b,c) p L T)
    (g : Layer.Good S x y a b c p q T) (ha : BestArc S x y b c p q i j e)
    (hl : 0 < L) (he : L ≤ c e) (hd : span v₀+2 ≤ d) (j₀ : Option (Fin n)) :
    Within (put H hk α.val v₀ i e (c e)) (applyArc T (S,(x,y),a,b,c) i j e j₀) p L T := by
  exact Within.roll_ok (v₀:=entry hk v₀ i e (c e)) H α hk (part_keep (T:=T) hv.part ha.right)
    hv.room (hv.ready.advance g ha hl he (tip_val hk hv.len)) hv.len
    (by simpa [entry,Journal.s,Journal.count,span,mul_add,add_assoc] using hd)

theorem span_put (H : Press K l n d k τ) (hk : 0 < k) (s : Alphabet K l) (h : ℕ) :
    span (put H hk s v₀ i e h) = span v₀ + 2 := by
  simp only [span,put,roll,entry,Journal.count,Journal.s]
  by_cases g : v₀.2.2+1 = k <;> simp [g] <;> omega

end WLMI.Panel
end
