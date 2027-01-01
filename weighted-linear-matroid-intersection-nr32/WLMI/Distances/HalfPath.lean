import WLMI.Distances.CongaEvent
import WLMI.Scaling.LayerAdjust

/-! # Factored exchange arcs with nonnegative lengths on both halves -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}

def join {X : Type} (u : Fin m → X) (v : Fin n → X) : Fin (m+n) → X :=
  fun i => Sum.elim u v (finSumFinEquiv.symm i)

@[simp] theorem joinL {X : Type} (u : Fin m → X) (v : Fin n → X) (i : Fin m) :
    join u v (Fin.castAdd n i) = u i := by simp [join]
@[simp] theorem joinR {X : Type} (u : Fin m → X) (v : Fin n → X) (j : Fin n) :
    join u v (Fin.natAdd m j) = v j := by simp [join]

theorem join_dot (u u' : Vec K m) (v v' : Vec K n) :
    join u v ⬝ᵥ join u' v' = u ⬝ᵥ u' + v ⬝ᵥ v' := by
  unfold dotProduct
  rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp [join]

abbrev Part (K : Type) (r n d : ℕ) := (Fin r → Vec K d) × (Fin n → Vec K d)
abbrev Parts (K : Type) (r n d : ℕ) := Part K r n d × Part K r n d
def Fitted (A : Tab K r n) (U : Part K r n d) := ∀ i e, U.1 i ⬝ᵥ U.2 e = A i e
def Fits (S : Pair K r n) (U : Parts K r n d) := Fitted S.1.1 U.1 ∧ Fitted S.2.1 U.2

abbrev Payload (r n : ℕ) := Fin r × Option (Fin n)
abbrev Point (K : Type) (r n d : ℕ) := Red K (Payload r n) (d+d)
abbrev Result (K : Type) (r n d : ℕ) := Hit K (Payload r n) (d+d) (n+r)
abbrev Bank (K : Type) (r n d k : ℕ) := Conga.Queue K (Payload r n) (d+d) (n+r) k
abbrev Edit (K : Type) (r n d : ℕ) := Event K (Payload r n) (d+d) (n+r)
abbrev Cols (r n : ℕ) := Fin n → Cand (Fin r)

def blue (U : Parts K r n d) (p : Wt n) (y : Wt r) : Cloud K (d+d) (n+r) :=
  join (fun e => (0-price (p e),join (U.1.2 e) (0 : Vec K d)))
       (fun j => (price (y j),join (0 : Vec K d) (U.2.1 j)))
def row (U : Parts K r n d) (x : Wt r) (i : Fin r) (s : Key) : Point K r n d :=
  ((s+price (x i),join (U.1.1 i) (0 : Vec K d)),i,none)
def col (U : Parts K r n d) (q : Wt n) (e : Fin n) (i : Fin r) (t : Key) : Point K r n d :=
  ((t-bid (q e),join (0 : Vec K d) (U.2.2 e)),i,some e)

def early (x : Wt r) (p : Wt n) (i : Fin r) (e : Fin n) (s : Key) :=
  s + price (x i) + (0-price (p e))
def late (y : Wt r) (q : Wt n) (e : Fin n) (j : Fin r) (a : Key) :=
  a - bid (q e) + price (y j)

structure Legal (S : Pair K r n) (x y : Wt r) (p q : Wt n) : Prop where
  l : ∀ {i e}, S.1.1 i e ≠ 0 → p e ≤ x i
  r : ∀ {j e}, S.2.1 j e ≠ 0 → q e ≤ y j

theorem total (x y : Wt r) (p q : Wt n) (i j : Fin r) (e : Fin n) (s : Key) :
    late y q e j (early x p i e s) = s + slack (gaps (weight p q)) (x,y) i j e := by
  have he : bid (gaps (weight p q) e) = price (p e) + bid (q e) := by
    apply ofLex.injective
    apply Prod.ext
    · change p e + q e + 1 - 1 = p e + q e; ring
    · rfl
  unfold late early slack
  rw [he]
  abel

theorem Legal.early (g : Legal S x y p q) (ha : S.1.1 i e ≠ 0) (s : Key) :
    s ≤ early x p i e s := by
  unfold Half.early
  rw [add_assoc]
  refine le_add_of_nonneg_right (key_nonneg ?_ ?_)
  · simp only [real_add,real_price,real_sub,real_zero]; linarith [g.l ha]
  · simp only [hops_add,hops_price,hops_sub,hops_zero]; norm_num

theorem Legal.late (g : Legal S x y p q) (ha : S.2.1 j e ≠ 0) (s : Key) :
    s ≤ late y q e j s := by
  unfold Half.late
  rw [sub_add_eq_add_sub,add_sub_assoc]
  refine le_add_of_nonneg_right (key_nonneg ?_ ?_)
  · simp only [real_price,real_bid,real_sub]; linarith [g.r ha]
  · simp

theorem Legal.nonneg (g : Legal S x y p q) :
    NonnegSlack S (gaps (weight p q)) (x,y) := by
  intro i j e ha
  apply Prod.Lex.lt_iff.mpr
  change 0 < x i + (y j - (p e + q e + 1 - 1)) ∨
    0 = x i + (y j - (p e + q e + 1 - 1)) ∧ (0:ℤ) < 0 + (0 - -1)
  rcases (show 0 ≤ x i + (y j - (p e + q e + 1 - 1)) by
    linarith [g.l ha.1,g.r ha.2]).lt_or_eq with h|h
  · exact .inl h
  · exact .inr ⟨h,by norm_num⟩

def mask (z : Tree r n) (c : Cols r n) : Flags (n+r) :=
  join (fun e => (c e).isNone) (fun j => (z.2.1 j).isNone)
def red (U : Parts K r n d) (x : Wt r) (q : Wt n) (z : Tree r n) (c : Cols r n)
    (w : Point K r n d) : Prop :=
  (∃ i s, z.1 i = some s ∧ row U x i s = w) ∨
  (∃ e i a, c e = some (a,i) ∧ col U q e i a = w)

variable {U : Parts K r n d} {z : Tree r n} {c : Cols r n}

theorem Fits.early (hu : Fits S U) :
    live (blue U p y) (mask z c) (row U x i s) (Fin.castAdd r e) ↔
    c e = none ∧ S.1.1 i e ≠ 0 := by
  simp [Conga.live,nextTo,blue,mask,row,join_dot,hu.1 i e]

theorem Fits.late (hu : Fits S U) :
    live (blue U p y) (mask z c) (col U q e i a) (Fin.natAdd n j) ↔
    z.2.1 j = none ∧ S.2.1 j e ≠ 0 := by
  simp [Conga.live,nextTo,blue,mask,col,join_dot,dotProduct_comm (U.2.2 e),hu.2 j e]

@[simp] theorem noRow :
    ¬live (blue U p y) (mask z c) (row U x i s) (Fin.natAdd n j) := by
  simp [Conga.live,nextTo,blue,mask,row,join_dot]
@[simp] theorem noCol :
    ¬live (blue U p y) (mask z c) (col U q e i a) (Fin.castAdd r f) := by
  simp [Conga.live,nextTo,blue,mask,col,join_dot]

@[simp] theorem row_cost :
    cost (blue U p y) (row U x i s) (Fin.castAdd r e) = early x p i e s := by
  simp [cost,blue,row,early]
@[simp] theorem col_cost :
    cost (blue U p y) (col U q e i a) (Fin.natAdd n j) = late y q e j a := by
  simp [cost,blue,col,late]

end WLMI.Half
end

/-! # Settling an intermediate column and settling a matched pair -/
noncomputable section
namespace WLMI.Half
open Function Delay Near Conga Layer LV
variable {K : Type} [Field K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {s t a b : Key}
  {U : Parts K r n d} {z : Tree r n} {c : Cols r n} {B : Bank K r n d k}

structure Lower (S : Pair K r n) (x y : Wt r) (p q : Wt n)
    (z : Tree r n) (c : Cols r n) (t : Key) : Prop where
  first : ∀ {i e s}, z.1 i = some s → c e = none → S.1.1 i e ≠ 0 → t ≤ early x p i e s
  last : ∀ {i e j a}, c e = some (a,i) → z.2.1 j = none → S.2.1 j e ≠ 0 → t ≤ late y q e j a

structure Paths (S : Pair K r n) (x y : Wt r) (p q : Wt n)
    (z : Tree r n) (c : Cols r n) : Prop where
  search : SearchOK S (gaps (weight p q)) (x,y) z
  via : ∀ {e i a}, c e = some (a,i) → S.1.1 i e ≠ 0 ∧
    ∃ s, z.1 i = some s ∧ a = early x p i e s
  min : ∀ {e i a u s}, c e = some (a,i) → z.1 u = some s → S.1.1 u e ≠ 0 → a ≤ early x p u e s
  before : ∀ {e i a}, c e = some (a,i) → Lower S x y p q z c a

theorem Paths.start (g : Legal S x y p q) :
    Paths S x y p q (initial S.1.2) (fun _ => none) := by
  refine ⟨initial_of_nonneg g.nonneg,?_,?_,?_⟩ <;> simp

theorem Paths.column (hp : Paths S x y p q z c) (g : Legal S x y p q)
    (hi : z.1 i = some s) (he : c e = none) (ha : S.1.1 i e ≠ 0)
    (ht : t = early x p i e s) (h : Lower S x y p q z c t) :
    Paths S x y p q z (update c e (some (t,i))) := by
  have hc : ∀ f u b, update c e (some (t,i)) f = some (b,u) →
      (f = e ∧ t = b ∧ i = u) ∨ c f = some (b,u) := by
    intro f u b hf
    by_cases hfe : f = e
    · subst f; exact .inl ⟨rfl,by simpa using hf⟩
    · exact .inr (by simpa [hfe] using hf)
  refine ⟨hp.search,?_,?_,?_⟩
  · intro f u b hf
    rcases hc f u b hf with ⟨rfl,rfl,rfl⟩|h'
    · exact ⟨ha,s,hi,ht⟩
    · exact hp.via h'
  · intro f u b v a hf hv hav
    rcases hc f u b hf with ⟨rfl,rfl,rfl⟩|h'
    · exact h.first hv he hav
    · exact hp.min h' hv hav
  · intro f u b hf
    have hb : b ≤ t := by
      rcases hc f u b hf with ⟨_,rfl,_⟩|h'
      · exact le_rfl
      · rw [ht]; exact (hp.before h').first hi he ha
    constructor
    · intro v f' a hv hf' h'
      by_cases hfe : f' = e
      · simp [hfe] at hf'
      · exact hb.trans (h.first hv (by simpa [hfe] using hf') h')
    · intro v f' j a hf' hj h'
      apply hb.trans
      rcases hc f' v a hf' with ⟨rfl,rfl,rfl⟩|hold
      · exact g.late h' t
      · exact h.last hold hj h'

theorem Paths.hit (hp : Paths S x y p q z c) (g : Legal S x y p q)
    (he : c e = some (a,i)) (hj : z.2.1 j = none) (ha : S.2.1 j e ≠ 0)
    (ht : t = late y q e j a) (h : Lower S x y p q z c t) :
    Cheapest S (gaps (weight p q)) (x,y) z (t,j,i,e) := by
  obtain ⟨hi,s,hz,hv⟩ := hp.via he
  refine ⟨⟨⟨hi,ha⟩,hj,s,hz,?_⟩,?_⟩
  · exact ht.trans (by rw [hv,total])
  · intro u v f b hf hu hv'
    rw [← total]
    cases hc : c f with
    | none => exact (h.first hu hc hf.1).trans (g.late hf.2 _)
    | some z' =>
      rcases z' with ⟨s',u'⟩
      exact (h.last hc hv' hf.2).trans
        (by unfold late; gcongr; exact hp.min hc hu hf.1)

theorem Paths.target (hp : Paths S x y p q z c) (g : Legal S x y p q)
    (hv : WLMI.Valid D F S) (he : c e = some (a,i)) (hj : z.2.1 j = none)
    (ha : S.2.1 j e ≠ 0) (ht : t = late y q e j a)
    (h : Lower S x y p q z c t) (hm : Matched S u j f) :
    Paths S x y p q (extend z j t i e u) c := by
  have hu : z.1 u = none := (hp.search.same _ _ _ hm).trans hj
  have hb {i' e' a'} (hc : c e' = some (a',i')) : a' ≤ t :=
    ht.symm ▸ (hp.before hc).last he hj ha
  have hz (u' s') (h' : (extend z j t i e u).1 u' = some s') :
      t = s' ∨ z.1 u' = some s' := by
    by_cases hh : u' = u
    · exact .inl (by simpa [extend,hh] using h')
    · exact .inr (by simpa [extend,hh] using h')
  refine ⟨hp.search.extend_nonneg hv g.nonneg (hp.hit g he hj ha ht h) hm,?_,?_,?_⟩
  · intro e' i' a' hc
    obtain ⟨hi,s,hs,hs'⟩ := hp.via hc
    have hn : i' ≠ u := by rintro rfl; rw [hu] at hs; contradiction
    exact ⟨hi,s,by simpa [extend,hn] using hs,hs'⟩
  · intro e' i' a' u' s' hc h' ha'
    rcases hz u' s' h' with rfl|h₁
    · exact (hb hc).trans (g.early ha' _)
    · exact hp.min hc h₁ ha'
  · intro e' i' a' hc
    constructor
    · intro v f' s' h' hf' ha'
      rcases hz v s' h' with rfl|h₁
      · exact (hb hc).trans (g.early ha' _)
      · exact (hp.before hc).first h₁ hf' ha'
    · intro v f' j' s' h' hj' ha'
      have hn : j' ≠ j := by rintro rfl; simp [extend,setB] at hj'
      exact (hp.before hc).last h' (by simpa [extend,setB,hn] using hj') ha'

end WLMI.Half
end
