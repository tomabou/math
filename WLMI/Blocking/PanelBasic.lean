import WLMI.Blocking.ThinBegin
import WLMI.Flow.ChaseResult

/-! # Narrow factors with pending pivots

The sparse part has at most one entry per row. The additional k
coordinates of each factor are row indicators and the associated sparse
rows. They make an entire rank-one update representable by two short
vectors. Later writes to those coordinates do not change earlier products.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}

abbrev Base (K : Type) (n d : ℕ) := Lab n (n+n) × Half.Part K n (n+n) d
abbrev Base.X (w : Base K n d) := w.2.1
abbrev Base.Y (w : Base K n d) := w.2.2

abbrev Box (K : Type) (n d k : ℕ) :=
  Lab k n × Height k × Tab K k (d+k) × Tab K k (d+k)
abbrev Box.rows (z : Box K n d k) := z.1
abbrev Box.height (z : Box K n d k) := z.2.1
abbrev Box.P (z : Box K n d k) := z.2.2.1
abbrev Box.Q (z : Box K n d k) := z.2.2.2
abbrev Pack (K : Type) (n d k : ℕ) := Base K n d × Box K n d k

def unitCol (t : Fin k) : Vec K k := fun r => if r = t then 1 else 0

def mark (M : Lab k n) (i : Fin n) : Vec K k :=
  fun t => if M t = some i then 1 else 0

def sparse (h : Lab n (n+n)) (M : Lab k n) (e : Fin (n+n)) : Vec K k :=
  fun t => if (M t).bind h = some e then 1 else 0

def left (B : Pack K n d k) (i : Fin n) :=
  Half.join (B.1.X i) (mark B.2.rows i)
def right (B : Pack K n d k) (e : Fin (n+n)) :=
  Half.join (B.1.Y e) (sparse B.1.1 B.2.rows e)

def dots (A : Tab K k m) (x : Vec K m) : Vec K k := fun t => x ⬝ᵥ A t
def mix (A : Tab K k m) (x : Vec K k) : Vec K m := fun i => ∑ t, x t * A t i

def U (B : Pack K n d k) (i : Fin n) := dots B.2.P (left B i)
def V (B : Pack K n d k) (e : Fin (n+n)) := dots B.2.Q (right B e)

def value (B : Pack K n d k) (i : Fin n) (e : Fin (n+n)) :=
  Far.spike B.1.1 i e + B.1.X i ⬝ᵥ B.1.Y e + U B i ⬝ᵥ V B e

def Fresh (z : Box K n d k) (t : Fin k) :=
  z.rows t = none ∧ z.P t = 0 ∧ z.Q t = 0 ∧
    ∀ r, z.P r (Fin.natAdd d t) = 0 ∧ z.Q r (Fin.natAdd d t) = 0

def column (B : Pack K n d k) (t : Fin k) (e : Fin (n+n)) :=
  Half.join (-(B.1.Y e)) (unitCol t) - mix B.2.P (V B e)

def row (B : Pack K n d k) (t : Fin k) (i : Fin n) :=
  Half.join (B.1.X i) (unitCol t) + mix B.2.Q (U B i)

def push (B : Pack K n d k) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (h : ℕ) :
    Pack K n d k :=
  (B.1,update B.2.rows t (some i),update B.2.height t h,
    update B.2.P t ((value B i e)⁻¹ • column B t e),update B.2.Q t (row B t i))

def empty (k : ℕ) (w : Base K n d) : Pack K n d k :=
  (w,(fun _ => none),0,0,0)

variable {w : Base K n d} {z : Box K n d k} {B : Pack K n d k}

theorem mix_dot (A : Tab K k m) (x : Vec K k) (y : Vec K m) :
    y ⬝ᵥ mix A x = x ⬝ᵥ dots A y := by
  simp only [mix,dots,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem unit_dot (x : Vec K k) (t : Fin k) : x ⬝ᵥ unitCol t = x t := by
  simp [unitCol,dotProduct]

theorem vary_dot {x : Vec K d} {y y' : Vec K k} {v : Vec K (d+k)}
    (ht : v (Fin.natAdd d t) = 0) (he : ∀ r, r ≠ t → y r = y' r) :
    Half.join x y ⬝ᵥ v = Half.join x y' ⬝ᵥ v := by
  apply sum_congr rfl
  intro r _
  obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective r
  · simp
  · by_cases f : i = t
    · simp [f,ht]
    · simp [he _ f]

theorem fixed_left (_g : Fresh B.2 t) (h : ℕ) (v : Vec K (d+k))
    (ht : v (Fin.natAdd d t) = 0) :
    left (push B t i e h) u ⬝ᵥ v = left B u ⬝ᵥ v := by
  exact vary_dot ht (by intro r hr; simp [push,Box.rows,mark,hr])

theorem fixed_right (_g : Fresh B.2 t) (h : ℕ) (v : Vec K (d+k))
    (ht : v (Fin.natAdd d t) = 0) :
    right (push B t i e h) f ⬝ᵥ v = right B f ⬝ᵥ v := by
  exact vary_dot ht (by intro r hr; simp [push,Box.rows,sparse,hr])

theorem keepU (g : Fresh B.2 t) (h : ℕ) (hr : r ≠ t) :
    U (push B t i e h) u r = U B u r := by
  unfold U dots
  change left _ u ⬝ᵥ update B.2.P t _ r = _
  rw [update_of_ne hr,fixed_left g _ _ (g.2.2.2 r).1]

theorem keepV (g : Fresh B.2 t) (h : ℕ) (hr : r ≠ t) :
    V (push B t i e h) f r = V B f r := by
  unfold V dots
  change right _ f ⬝ᵥ update B.2.Q t _ r = _
  rw [update_of_ne hr,fixed_right g _ _ (g.2.2.2 r).2]

end WLMI.Panel
end

/-! # Exactness of one buffered pivot, including the changed pivot row -/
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

variable {h : ℕ}
theorem newU (g : Fresh B.2 t) (hz : ∀ i, B.1.1 i ≠ some e) :
    U (push B t i e h) u t =
      (value B i e)⁻¹ * ((if u = i then 1 else 0) - value B u e) := by
  unfold U dots
  change left _ u ⬝ᵥ update B.2.P t _ t = _
  rw [update_self,dotProduct_smul,smul_eq_mul,column,dotProduct_sub,mix_dot]
  have eq : dots B.2.P (left (push B t i e h) u) = U B u :=
    funext fun r => fixed_left g h _ (g.2.2.2 r).1
  rw [eq,dotProduct_comm (V B e)]
  have hd : left (push B t i e h) u ⬝ᵥ Half.join (-(B.1.Y e)) (unitCol t) =
      -(B.1.X u ⬝ᵥ B.1.Y e) + if u = i then (1:K) else 0 := by
    rw [left,Half.join_dot,dotProduct_neg,unit_dot]
    simp [mark,push,Box.rows,eq_comm]
  rw [hd]
  congr 1
  rw [value,Far.spike,ite_eq_right (hz u)]
  ring

theorem newV (g : Fresh B.2 t) :
    V (push B t i e h) f t = value B i f := by
  unfold V dots
  change right _ f ⬝ᵥ update B.2.Q t _ t = _
  rw [update_self,row,dotProduct_add,mix_dot]
  have eq : dots B.2.Q (right (push B t i e h) f) = V B f :=
    funext fun r => fixed_right g h _ (g.2.2.2 r).2
  rw [eq]
  have hd : right (push B t i e h) f ⬝ᵥ Half.join (B.1.X i) (unitCol t) =
      B.1.X i ⬝ᵥ B.1.Y f + Far.spike B.1.1 i f := by
    rw [right,Half.join_dot,unit_dot,dotProduct_comm]
    simp [sparse,push,Box.rows,Far.spike]
  rw [hd,add_comm _ (Far.spike ..)]; rfl

theorem dot_grow {s s' v v' : Vec K k} (a : ∀ r, r ≠ t → s' r = s r)
    (b : ∀ r, r ≠ t → v' r = v r) (g : s t = 0) :
    s' ⬝ᵥ v' = s ⬝ᵥ v + s' t*v' t := by
  unfold dotProduct
  rw [← sum_erase_add _ _ (mem_univ t),← sum_erase_add univ (fun r => s r*v r) (mem_univ t)]
  rw [g,zero_mul,add_zero]
  congr 1
  exact sum_congr rfl fun r hr => by rw [a r (mem_erase.mp hr).1,b r (mem_erase.mp hr).1]

theorem value_ok (g : Fresh B.2 t) (hz : ∀ u, B.1.1 u ≠ some e)
    (hd : value B i e ≠ 0) (h : ℕ) :
    value (push B t i e h) = pivot (value B) i e := by
  funext u f
  have eq := dot_grow (s:=U B u) (v:=V B f)
    (s':=U (push B t i e h) u) (v':=V (push B t i e h) f)
    (t:=t) (fun _ hr => keepU g h hr) (fun _ hr => keepV g h hr)
    (by simp [U,dots,g.2.1])
  change Far.spike B.1.1 u f + B.1.X u ⬝ᵥ B.1.Y f + U (push B t i e h) u ⬝ᵥ V _ f = _
  rw [eq,← add_assoc,newU g hz,newV g]
  change value B u f + _ = _
  unfold pivot
  by_cases hu : u = i
  · subst u; rw [ite_eq_left rfl,ite_eq_left rfl]; field_simp; ring
  · rw [ite_eq_right hu,ite_eq_right hu,div_eq_mul_inv]; ring

theorem Fresh.other (g : Fresh B.2 r) (hr : r ≠ t) :
    Fresh (push B t i e h).2 r := by
  obtain ⟨ha,hb,hc,hd⟩ := g
  have hx : ∀ x, mix B.2.P x (Fin.natAdd d r) = 0 := by
    intro x; exact sum_eq_zero fun t _ => by rw [(hd t).1,mul_zero]
  have hy : ∀ x, mix B.2.Q x (Fin.natAdd d r) = 0 := by
    intro x; exact sum_eq_zero fun t _ => by rw [(hd t).2,mul_zero]
  refine ⟨by simpa [push,Box.rows,hr] using ha,by simpa [push,Box.P,hr] using hb,
    by simpa [push,Box.Q,hr] using hc,fun s => ?_⟩
  by_cases hs : s = t
  · subst s
    change update B.2.P t _ t _ = 0 ∧ update B.2.Q t _ t _ = 0
    simp [column,row,unitCol,hx,hy,hr]
  · simpa [push,Box.P,Box.Q,hs] using hd s

end WLMI.Panel
end

/-! # Locality of nonzero corrections between two tight endpoints -/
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

def Retains (w : Base K n d) (S : Pair K n (n+n)) :=
  ∀ {i e}, w.1 i = some e → S.1.2 i = some e

structure Stored (w : Base K n d) (S : Pair K n (n+n)) : Prop where
  form : Far.Form S.1.1 w.1 w.2
  keep : Retains w S

def Survive {m : ℕ} (L : ℕ) (a a' : Height m) := ∀ u, L ≤ a' u → a' u = a u

theorem Survive.refl {m : ℕ} (L : ℕ) (a : Height m) : Survive L a a := fun _ _ => rfl

theorem Survive.trans {m : ℕ} {a a' a'' : Height m}
    (g : Survive L a a') (h : Survive L a' a'') : Survive L a a'' :=
  fun i w => (h _ w).trans (g _ (by rw [← h _ w]; exact w))

theorem Survive.drop {m d : ℕ} {a : Height m} {i : Fin m} (h : d < L) :
    Survive L a (update a i d) := by
  intro j hj
  by_cases he : j = i
  · simp [he,h.not_ge] at hj
  · simp [he]

structure Tracks (B : Pack K n d k) (m : ℕ) (S : Pair K n (n+n)) (x : Wt n) (a : Height n)
    (c : Height (n+n)) (p : Wt (n+n)) (L T : ℕ) : Prop where
  exact : value B = S.1.1
  free : ∀ t : Fin k, m ≤ t.val → Fresh B.2 t
  keep : ∀ {i e}, B.1.1 i = some e → (∀ t, B.2.rows t ≠ some i) → S.1.2 i = some e
  off : ∀ {i e}, B.1.1 i = some e → c e < L
  between : ∀ {t i e}, U B i t * V B e t ≠ 0 → L ≤ c e → x i = p e →
    c e ≤ B.2.height t ∧ B.2.height t < T ∧ (L ≤ a i → B.2.height t < a i)

theorem Stored.empty (hw : Stored w S) (hv : Valid D (partition K n) S)
    (g : Layer.Good S x y a b c p q T) (hl : 0 < L) :
    Tracks (Panel.empty k w) 0 S x a c p L T := by
  refine ⟨?_,fun _ _ => ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩,fun he _ => hw.keep he,?_,?_⟩
  · funext i e; rw [hw.form]
    have hu : U (Panel.empty k w) i = 0 := funext fun t => by simp [U,dots,Panel.empty,Box.P]
    rw [value,hu,zero_dotProduct,add_zero]; rfl
  · intro i e h
    have hi := hw.keep h
    obtain ⟨j,hj⟩ := hv.mate hi
    rwa [(g.pair (i:=i) (j:=j) (e:=e) ⟨hi,hj⟩).2.2.2]
  · intro t i e h; simp [U,Panel.empty,dots,Box.P] at h

variable {a' : Height n} {c' : Height (n+n)}

theorem Tracks.lower (hb : Tracks B m S x a c p L T) (ha : Survive L a a') (hc : Survive L c c') :
    Tracks B m S x a' c' p L T := by
  refine ⟨hb.exact,hb.free,hb.keep,?_,?_⟩
  · intro i f he; by_contra! h
    rw [hc f h] at h
    exact (hb.off he).not_ge h
  · intro t i e h he hi
    have ee := hc e he; rw [ee] at he ⊢
    obtain ⟨l,k,r⟩ := hb.between h he hi
    refine ⟨l,k,fun g => ?_⟩
    have ee := ha i g; rw [ee] at g ⊢
    exact r g

theorem Tracks.zero (hb : Tracks B m S x a c p L T) (he : L ≤ c e) (u : Fin n) :
    B.1.1 u ≠ some e := fun g => (hb.off g).not_ge he

def stableStep (S : Pair K n (n+n)) (i j : Fin n) (e : Fin (n+n))
    (β : Lab n (n+n)) := change S i j e (update S.1.2 i (some e)) β

theorem Tracks.push (hb : Tracks B m S x a c p L T)
    (g : Layer.Good S x y a b c p q T) (ha : BestArc S x y b c p q i j e)
    (hl : 0 < L) (he : L ≤ c e) (ht : t.val = m) (β : Lab n (n+n)) :
    Tracks (Panel.push B t i e (c e)) (m+1) (stableStep S i j e β) x (update a i T)
      (update c e 0) p L T := by
  have h := hb.free t ht.ge
  have hz := hb.zero he
  have hp : value B i e ≠ 0 := by rw [hb.exact]; exact ha.left.1
  refine ⟨by rw [value_ok h hz hp,hb.exact]; rfl,
    fun r hr => Fresh.other (hb.free r (by omega)) (by intro hr; subst r; omega),
    ?_,?_,?_⟩
  · intro u f hf hw
    have hu : u ≠ i := by rintro rfl; exact hw t (update_self ..)
    have hw' : ∀ r, B.2.rows r ≠ some u := by
      intro r
      by_cases hr : r = t
      · subst r; rw [h.1]; simp
      · have w := hw r
        simpa [Panel.push,Box.rows,hr] using w
    change update S.1.2 i (some e) u = _
    rw [update_of_ne hu]; exact hb.keep hf hw'
  · intro u f hf
    by_cases hfe : f = e
    · simp [hfe,hl]
    · rw [update_of_ne hfe]; exact hb.off hf
  · intro r u f hne hf hx
    have hfe : f ≠ e := by rintro rfl; rw [update_self] at hf; omega
    rw [update_of_ne hfe] at hf ⊢
    change _ ≤ update B.2.height t (c e) r ∧ update B.2.height t (c e) r < T ∧
      (_ → update B.2.height t (c e) r < _)
    by_cases hr : r = t
    · subst r
      rw [newU h hz,newV h,hb.exact] at hne
      rw [update_self]
      have hi : S.1.1 i f ≠ 0 := right_ne_zero_of_mul hne
      have hp := ha.left.2
      have hh := g.l hi
      have h₁ : p e ≤ x u := by
        by_cases hu : u = i
        · rw [hu,hp]
        · exact g.l (by intro hn; simp [hu,hn] at hne)
      have h₂ := ha.high (f:=f) ⟨hi,by linarith⟩
      refine ⟨h₂,g.cap _,fun _ => ?_⟩
      by_cases hu : u = i
      · rw [hu,update_self]; exact g.cap _
      · rw [update_of_ne hu]
        exact g.lt (i:=u) (e:=e) ⟨by intro hn; simp [hu,hn] at hne,by linarith⟩
    · rw [keepU h _ hr,keepV h _ hr] at hne
      rw [update_of_ne hr]
      obtain ⟨l,u₀,k⟩ := hb.between hne hf hx
      refine ⟨l,u₀,fun hu => ?_⟩
      by_cases hui : u = i
      · rw [hui,update_self]; exact u₀
      · rw [update_of_ne hui] at hu ⊢
        exact k hu

end WLMI.Panel
end

/-! # Short vector operations and encoded rows of a pending block -/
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

def dot {f g : X → Vec K d} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => f z ⬝ᵥ g z) (A₁+A₂+1+(3+d*60)) :=
  (a.pair b).seq dotCode

def dotsCode : Build K (fun z : Tab K k m × Vec K m => dots z.1 z.2)
    (100*(k+1)*(m+1)) := by
  apply Build.limit
  · unfold dots
    apply table; apply dot <;> scalar
  · ring_nf; omega

def mixCode : Build K (fun z : Tab K k m × Vec K k => mix z.1 z.2)
    (100*(k+1)*(m+1)) := by
  apply Build.limit
  · unfold mix
    apply table; apply MM.sigma; apply kmul <;> scalar
  · ring_nf; omega

def mixC {f : X → Tab K k m} {g : X → Vec K k} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => mix (f z) (g z)) (A₁+A₂+1+100*(k+1)*(m+1)) :=
  (a.pair b).seq mixCode

def dotsC {f : X → Tab K k m} {g : X → Vec K m} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => dots (f z) (g z)) (A₁+A₂+1+100*(k+1)*(m+1)) :=
  (a.pair b).seq dotsCode

def minusCode : Build K (fun z : Vec K m × Vec K m => z.1 - z.2) (1+m*40) := by
  apply Build.limit
  · apply table; simp only [Pi.sub_apply]; scalar
  · ring_nf; omega

def negCode : Build K (fun z : Vec K m => -z) (1+m*40) := by
  apply Build.limit
  · apply table; simp only [Pi.neg_apply,← zero_sub]
    apply ksub (atom .kzero); scalar
  · ring_nf; omega

def plusC {f g : X → Vec K d} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => f z + g z) (A₁+A₂+1+(1+d*40)) := (a.pair b).seq vplus

def minusC {f g : X → Vec K d} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => f z - g z) (A₁+A₂+1+(1+d*40)) := (a.pair b).seq minusCode

def divCode : Build K (fun z : K × Vec K m => z.1⁻¹ • z.2) (1+m*60) := by
  apply Build.limit
  · apply table; simp only [Pi.smul_apply,smul_eq_mul]
    apply kmul ((atom .fst).proj₁.seq (atom .kinv)); scalar
  · ring_nf; omega

def unitCode : Build K (@unitCol K _ k) (1+k*40) := by
  apply Build.limit
  · unfold unitCol; apply table; chrom
  · norm_num; omega

def markCode : Build K (fun z : Lab k n × Fin n => (mark z.1 z.2 : Vec K k)) (1+k*100) := by
  apply Build.limit
  · unfold mark; apply table; chrom
  · norm_num; omega

def sparseCode : Build K (fun z : Lab n (n+n) × Lab k n × Fin (n+n) =>
    (sparse z.1 z.2.1 z.2.2 : Vec K k)) (1+k*120) := by
  apply Build.limit
  · unfold sparse; apply table; apply Build.cond
    · apply isLabel
      · apply Conga.bindO (f:=fun z : (Lab n (n+n) × Lab k n × Fin (n+n)) × Fin k => z.1.1)
          <;> scalar
      · scalar
    · exact atom .kone
    · exact atom .kzero
  · norm_num; omega

def leftCode : Build K (fun z : Pack K n d k × Fin n => Panel.left z.1 z.2) (400*(d+k+1)) := by
  apply Build.limit
  · unfold Panel.left Base.X Box.rows
    apply Half.combine
    · scalar
    · exact (pair (atom .fst).proj₂.proj₁ (atom .snd)).seq markCode
  · ring_nf; omega

def rightCode : Build K (fun z : Pack K n d k × Fin (n+n) => Panel.right z.1 z.2)
    (400*(d+k+1)) := by
  apply Build.limit
  · unfold Panel.right Base.Y Box.rows
    apply Half.combine
    · scalar
    · exact (pair (atom .fst).proj₁.proj₁ (pair (atom .fst).proj₂.proj₁
        (atom .snd))).seq sparseCode
  · ring_nf; omega

def UC {f : X → Pack K n d k} {g : X → Fin n} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => U (f z) (g z))
      (A₁+8+(A₁+A₂+1+400*(d+k+1))+1+100*(k+1)*(d+k+1)) :=
  dotsC a.proj₂.proj₂.proj₂.proj₁ ((a.pair b).seq leftCode)

def VC {f : X → Pack K n d k} {g : X → Fin (n+n)} (a : Build K f A₁) (b : Build K g A₂) :
    Build K (fun z => V (f z) (g z))
      (A₁+8+(A₁+A₂+1+400*(d+k+1))+1+100*(k+1)*(d+k+1)) :=
  dotsC a.proj₂.proj₂.proj₂.proj₂ ((a.pair b).seq rightCode)

end WLMI.Panel
end
