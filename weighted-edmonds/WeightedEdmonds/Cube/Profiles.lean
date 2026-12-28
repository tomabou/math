import WeightedEdmonds.Cube.Subtables

/-!
# Ordered slot coordinates for actual lower rows

An ambient label, accompanied by one color, occupies a diagonal slot.
The function decode uses the ordered labels of the current finite set.
It remains constant under a carried inclusion and distinguishes all
formatted and unformatted slot words of a fixed arity.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot

open OI Weighted.Falling.Rows

variable {Ω : Type} [LinearOrder Ω] {d s n : ℕ} (A T : Finset Ω)

abbrev Symbol (Ω : Type) := Option ((Ω × ℕ) × (Ω × ℕ))

def convert (e : A.card = n) (x : Fin n × Fin d) : Ω × ℕ :=
  (A.orderEmbOfFin e x.1,x.2.val)

def decodeSlot (e : A.card = n) : OI.Slot d n → Symbol Ω :=
  Option.map (Prod.map (convert A e) (convert A e))

def decode (p : Pivot d s) (e : A.card = p.n) : Fin s → Symbol Ω :=
  decodeSlot A e ∘ p.coord

theorem decode_injective (p u : Pivot d s) (e : A.card = p.n) (f : A.card = u.n)
    (h : decode A p e = decode A u f) : p = u := by
  have hinj {n : ℕ} (e : A.card = n) : Function.Injective (convert (d := d) A e) := by
    intro x y hxy
    exact Prod.ext ((A.orderEmbOfFin e).injective (congrArg Prod.fst hxy))
      (Fin.ext (congrArg Prod.snd hxy))
  cases p with
  | mk a p =>
    cases u with
    | mk b u =>
      change A.card = a at e
      change A.card = b at f
      subst a b
      have hh : Function.Injective (decodeSlot (d := d) A (n := A.card) rfl) := by
        intro x y he
        cases x <;> cases y <;> simp only [decodeSlot,Option.map_none,Option.map_some,
          Option.some.injEq,reduceCtorEq] at he
        all_goals try rfl
        exact congrArg some (Prod.ext (hinj rfl (congrArg Prod.fst he))
            (hinj rfl (congrArg Prod.snd he)))
      exact congrArg (Pivot.mk A.card) (funext fun i => hh (congrFun h i))

theorem decode_carried {p u : Pivot d s} (e : A.card = p.n) (f : T.card = u.n)
    (h : Carried A T p u) : decode A p e = decode T u f := by
  obtain ⟨_,_,g,hg,he⟩ := h
  funext i
  change decodeSlot A e (p.coord i) = decodeSlot T f (u.coord i)
  rw [← hg]
  cases p.coord i <;> simp [decodeSlot,move,Prod.map,convert,he]

def put (d : ℕ) (x : Ω) (a : ℕ) : OI.Slot d A.card :=
  if h : x ∈ A ∧ a < d then
    let c := ((A.orderIsoOfFin rfl).symm ⟨x,h.1⟩, (⟨a,h.2⟩ : Fin d))
    some (c,c)
  else none

theorem decode_put {x : Ω} {a : ℕ} (h : x ∈ A) (ha : a < d) :
    decodeSlot A rfl (put A d x a) = some ((x,a),(x,a)) := by
  have he : A.orderEmbOfFin rfl ((A.orderIsoOfFin rfl).symm ⟨x,h⟩) = x := by
    rw [← Finset.coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]
  simp [put,h,ha,decodeSlot,convert,he]

end WeightedCube.Carrier.Slot

end

/-!
# Encoding sparse bounded-degree exponents in a fixed number of slots

Colors 1 to n represent positive exponents. Color 0 singles out raw
observations. A constant coefficient has an entirely empty word.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot

open OI

variable {Ω : Type} [LinearOrder Ω] {n s : ℕ} (A : Finset Ω)

abbrev Name (Ω : Type) := (Ω →₀ ℕ) ⊕ Ω

def supp : Name Ω → Finset Ω
  | Sum.inl a => a.support
  | Sum.inr i => {i}

def color : Name Ω → Ω → ℕ
  | Sum.inl a => a
  | Sum.inr _ => fun _ => 0

def Has (z : Name Ω) (i : Ω) (a : ℕ) := i ∈ supp z ∧ color z i = a

omit [LinearOrder Ω] in
theorem names_eq (x y : Name Ω) (h : ∀ i a, Has x i a ↔ Has y i a) : x = y := by
  cases x <;> cases y
  · rename_i x y
    apply congrArg Sum.inl
    ext i
    have he := h i (x i)
    have hf := h i (y i)
    simp only [Has,supp,color,Finsupp.mem_support_iff] at he hf
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> simp_all
  · rename_i x j
    have hh := h j 0
    simp [Has,supp,color,Finsupp.mem_support_iff] at hh
  · rename_i i y
    have hh := h i 0
    simp [Has,supp,color,Finsupp.mem_support_iff] at hh
  · rename_i i j
    have hh := h i 0
    simp [Has,supp,color] at hh
    exact congrArg Sum.inr hh

def word (s : ℕ) (z : Name Ω) (i : Fin s) : Symbol Ω :=
  if h : i.val < (supp z).card then
    let x := (supp z).orderEmbOfFin rfl ⟨i.val,h⟩
    some ((x,color z x),(x,color z x))
  else none

theorem word_spec {z : Name Ω} (hz : (supp z).card ≤ s) (x : Ω) (a : ℕ) :
    (∃ i, word s z i = some ((x,a),(x,a))) ↔ Has z x a := by
  constructor
  · rintro ⟨i,hi⟩
    unfold word at hi
    split at hi
    · simp only [Option.some.injEq,Prod.mk.injEq] at hi
      exact ⟨hi.1.1 ▸ (supp z).orderEmbOfFin_mem rfl _, by rw [← hi.1.1]; exact hi.1.2⟩
    · contradiction
  · rintro ⟨hx,rfl⟩
    let j := ((supp z).orderIsoOfFin rfl).symm ⟨x,hx⟩
    have he : (supp z).orderEmbOfFin rfl j = x := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp only [j,OrderIso.apply_symm_apply]
    refine ⟨⟨j.val,j.isLt.trans_le hz⟩,?_⟩
    rw [word,dif_pos j.isLt]
    change some (((supp z).orderEmbOfFin rfl j,_),_) = _
    simp only [he]

theorem word_injective (x y : Name Ω) (hx : (supp x).card ≤ s) (hy : (supp y).card ≤ s)
    (h : word s x = word s y) : x = y := by
  apply names_eq
  intro i a
  rw [← word_spec hx,← word_spec hy,h]

end WeightedCube.Carrier.Slot

end

/-!
# The encoding commutes with every realized pattern embedding

A row of the observation tuple is encoded by the ordered list of
coordinates in its ambient support, padded by empty slots. Realization
of a slot embedding forces the resulting word to be the code of the
literal inclusion, because decoding commutes with realization.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot

open OI Weighted.Falling.Rows

variable {Ω : Type} [LinearOrder Ω] {n s : ℕ} (A T : Finset Ω)

abbrev Entry := WeightedCube.Carrier.Rows A n ⊕ A

def lower (n s : ℕ) : Set (Entry (n := n) A) :=
  {i | (supp (ambientRow A n i)).card ≤ s}

omit [LinearOrder Ω] in
theorem raw_lower (hs : 0 < s) (i : A) :
    (Sum.inr i) ∈ lower A n s := by
  change ({i.val} : Finset Ω).card ≤ s
  rw [Finset.card_singleton]
  exact hs

theorem ambient_good (i : Entry (n := n) A) (j : Ω)
    (h : j ∈ supp (ambientRow A n i)) :
    j ∈ A ∧ color (ambientRow A n i) j < n+1 := by
  cases i with
  | inl a =>
    change j ∈ (exponent A n a).support at h
    have hj : j ∈ A := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp h (exponent_support A n a j hn)
    refine ⟨hj,?_⟩
    change exponent A n a j < n+1
    rw [exponent_inside A n a ⟨j,hj⟩]
    exact (a ⟨j,hj⟩).isLt
  | inr a =>
    change j ∈ ({a.val} : Finset Ω) at h
    exact ⟨(Finset.mem_singleton.mp h).symm ▸ a.property,Nat.succ_pos _⟩

theorem support_box (a : Rows A n) :
    (exponent A n a).support =
      (Finset.univ.filter (fun i : A => a i ≠ 0)).image (Subtype.val : A → Ω) := by
  ext j
  by_cases hj : j ∈ A
  · rw [Finsupp.mem_support_iff,exponent_inside A n a ⟨j,hj⟩]
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨⟨j,hj⟩,fun e => h (congrArg Fin.val e),rfl⟩
    · rintro ⟨i,hi,rfl⟩ h
      exact hi (Fin.ext h)
  · have hn : ∀ i : A, i.val ≠ j := fun i e => hj (e ▸ i.property)
    simp [Finsupp.mem_support_iff,exponent_support A n a _ hj,hn]

theorem inl_lower (s : ℕ) (a : Rows A n) :
    (Sum.inl a) ∈ lower A n s ↔
      (Finset.univ.filter (fun i : A => a i ≠ 0)).card ≤ s := by
  change (exponent A n a).support.card ≤ s ↔ _
  rw [support_box,Finset.card_image_of_injective _ Subtype.val_injective]

def encode (n s : ℕ) (i : Entry (n := n) A) : Pivot (n+1) s where
  n := A.card
  coord t :=
    let z := ambientRow A n i
    if h : t.val < (supp z).card then
      let x := (supp z).orderEmbOfFin rfl ⟨t.val,h⟩
      put A (n+1) x (color z x)
    else none

theorem decode_encode (n s : ℕ) (i : Entry (n := n) A) :
    decode A (encode A n s i) rfl = word s (ambientRow A n i) := by
  funext t
  let z := ambientRow A n i
  by_cases h : t.val < (supp (ambientRow A n i)).card
  · let x := (supp z).orderEmbOfFin rfl ⟨t.val,h⟩
    obtain ⟨hx,ha⟩ := ambient_good A i x ((supp z).orderEmbOfFin_mem rfl _)
    simp only [decode,encode,word,Function.comp_apply,dif_pos h]
    exact decode_put A hx ha
  · simp only [decode,encode,word,Function.comp_apply,dif_neg h,decodeSlot,Option.map_none]

theorem encode_injOn (n s : ℕ) :
    Set.InjOn (encode A n s) (lower A n s) := by
  intro i hi j hj he
  apply ambientRow_injective A n
  refine word_injective _ _ hi hj ?_
  rw [← decode_encode,← decode_encode]
  have hh : ∀ p : Pivot (n+1) s, ∀ e : A.card = p.n,
      p = encode A n s j → decode A p e = decode A (encode A n s j) rfl := by
    rintro _ _ rfl
    rfl
  exact hh _ rfl he

theorem lower_inclusion (h : A ⊆ T) (i : Entry (n := n) A) (hi : i ∈ lower A n s) :
    inclusion A T n h i ∈ lower T n s := by
  change (supp (ambientRow T n (inclusion A T n h i))).card ≤ s
  rw [ambient_inclusion]
  exact hi

theorem encode_carried (h : A ⊆ T) (i : Entry (n := n) A) (u : Pivot (n+1) s)
    (hc : Carried A T (encode A n s i) u) :
    u = encode T n s (inclusion A T n h i) := by
  have e := hc.choose_spec.choose
  apply decode_injective T _ _ e rfl
  rw [← decode_carried A T rfl e hc,decode_encode,decode_encode,ambient_inclusion]

end WeightedCube.Carrier.Slot

end

/-!
# From finite lower-row sets to ordered-injection data

Sample zero repeats sample one. Sets above the observation limit use the
entire finite slot pool at every sample. This makes inheritance total
without assuming any charts above the limit.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot

open OI Weighted.Falling.Rows
open scoped Classical

variable {Ω : Type} [LinearOrder Ω] {n s : ℕ} (A : Finset Ω)

def pack (s : ℕ) (J : Set (Entry (n := n) A)) : Finset (Pivot (n+1) s) :=
  J.toFinset.image (encode A n s)

theorem mem_pack {i : Entry (n := n) A} {J : Set (Entry (n := n) A)}
    (h : i ∈ J) : encode A n s i ∈ pack A s J :=
  Finset.mem_image.mpr ⟨i,Set.mem_toFinset.mpr h,rfl⟩

theorem unpack {u : Pivot (n+1) s} {J : Set (Entry (n := n) A)}
    (h : u ∈ pack A s J) : ∃ i ∈ J, encode A n s i = u := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨i,Set.mem_toFinset.mp hi,rfl⟩

theorem pack_card (J : Set (Entry (n := n) A)) (hJ : J ⊆ lower A n s) :
    (pack A s J).card = J.ncard := by
  rw [pack,Finset.card_image_of_injOn]
  · rw [Set.ncard_eq_toFinset_card']
  · exact (encode_injOn A n s).mono (by simpa using hJ)

theorem sentinel {α : Type} [DecidableEq α] (N : ℕ) (f : ℕ → Finset α) :
    (events N (fun q => f (q-1)) 0).card ≤ (events (N-1) f 0).card := by
  have pos (q) (hq : q ∈ events N (fun j => f (j-1)) 0) : 0 < q := by
    by_contra h
    have he : q = 0 := by omega
    subst q
    exact (Finset.mem_filter.mp hq).2.2 rfl
  apply Finset.card_le_card_of_injOn (fun i => i-1)
  · intro i hi
    have hp := pos i hi
    change i ∈ events N (fun j => f (j-1)) 0 at hi
    obtain ⟨hi',_,hn⟩ := Finset.mem_filter.mp hi
    have hl := Finset.mem_range.mp hi'
    change i-1 ∈ events (N-1) f 0
    change f (i-1) ≠ f (i+1-1) at hn
    rw [Nat.add_sub_cancel] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.zero_le _,by
      rw [Nat.sub_add_cancel hp]
      exact hn⟩
  · intro i hi j hj he
    have h₁ := pos i hi
    have h₂ := pos j hj
    change i - 1 = j - 1 at he
    omega

structure Profile (Ω : Type) [LinearOrder Ω] (n s N M : ℕ) (C : ℕ → ℕ) where
  pos : 0 < N
  rows : ∀ T : Finset Ω, T.card ≤ M → ℕ → Set (Entry (n := n) T)
  low : ∀ T h q, q < N → rows T h q ⊆ lower T n s
  updates : ∀ T h, (events (N-1) (fun q => pack T s (rows T h q)) 0).card ≤ C T.card
  trend : ∀ T h p q, p < N → q ≤ p → (rows T h p).ncard ≤ (rows T h q).ncard
  carry : ∀ A T ha ht (h : A ⊆ T) q, q < N → ∀ i ∈ rows A ha q,
    inclusion A T n h i ∈ rows T ht q

namespace Profile

variable {N M : ℕ} {C : ℕ → ℕ} (V : Profile Ω n s N M C)

def group (T : Finset Ω) (q : ℕ) :=
  if h : T.card ≤ M then pack T s (V.rows T h (q-1)) else pool (n+1) s T.card

theorem group_live (h : A.card ≤ M) (q : ℕ) :
    V.group A q = pack A s (V.rows A h (q-1)) := by
  rw [group,dif_pos h]

theorem group_above (h : ¬ A.card ≤ M) (q : ℕ) :
    V.group A q = pool (n+1) s A.card := by
  rw [group,dif_neg h]

def data : Data (n+1) s Ω C where
  P := N
  rows := V.group
  arity T q _ u hu := by
    by_cases ht : T.card ≤ M
    · rw [V.group_live T ht] at hu
      obtain ⟨_,_,rfl⟩ := unpack T hu
      rfl
    · rw [V.group_above T ht] at hu
      exact mem_pool.mp hu
  changes T := by
    by_cases ht : T.card ≤ M
    · rw [funext (V.group_live T ht)]
      exact (sentinel N (fun q => pack T s (V.rows T ht q))).trans (V.updates T ht)
    · rw [funext (V.group_above T ht)]
      simp [events]
  trend T p q hp hq := by
    by_cases ht : T.card ≤ M
    · have hn := V.pos
      rw [V.group_live T ht,V.group_live T ht,pack_card _ _ (V.low T ht _ (by omega)),
        pack_card _ _ (V.low T ht _ (by omega))]
      exact V.trend T ht _ _ (by omega) (by omega)
    · rw [V.group_above T ht,V.group_above T ht]
  carry A T h q hq u v hc hu := by
    by_cases ht : T.card ≤ M
    · have ha := (Finset.card_le_card h).trans ht
      rw [V.group_live A ha] at hu
      obtain ⟨i,hi,rfl⟩ := unpack A hu
      rw [V.group_live T ht,encode_carried A T h _ _ hc]
      have hn := V.pos
      exact mem_pack T (V.carry A T ha ht h _ (by omega) _ hi)
    · rw [V.group_above T ht,mem_pool]
      exact hc.choose_spec.choose.symm

end Profile

end WeightedCube.Carrier.Slot

end

/-!
# Nonexceptional samples are covered by literal small subtables

The ordered-injection selection theorem supplies abstract coverage by
slot embeddings. Decoding shows that each nonpivot in a covered table
is the zero-padded copy of a nonpivot of an actual smaller table.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Slot.Profile

open OI Weighted.Falling.Rows

variable {Ω : Type} [LinearOrder Ω] {n s N M : ℕ} {C k : ℕ → ℕ}
    (V : Profile Ω n s N M C) (hk : Monotone k)

theorem chart (T : Finset Ω) (hT : T.card ≤ M) {q : ℕ} (hq : q ≤ N) :
    ((sample hk V.data).col T q).2 = pack T s (V.rows T hT (q-1)) := by
  change V.group T (min q N) = _
  rw [min_eq_left hq,V.group_live T hT]

theorem ordinary (T : Finset Ω) (hT : T.card ≤ M) {j q : ℕ} (hq : q+1 ≤ N)
    (h : ¬ (sample hk V.data).Bad T j (q+1)) :
    ∀ i ∈ V.rows T hT q,
      ∃ A : Finset Ω, ∃ hA : A ⊆ T, ∃ hM : A.card ≤ M,
        A.card ≤ k j ∧ ∃ a ∈ V.rows A hM q, inclusion A T n hA a = i := by
  intro i hi
  have hc : (sample hk V.data).Covered T (q+1) (k j) (encode T n s i) := by
    by_contra hn
    apply h
    refine ⟨encode T n s i,?_,hn⟩
    rw [V.chart hk T hT hq,Nat.add_sub_cancel]
    exact mem_pack _ hi
  obtain ⟨A,hA,ha,u,hu,hc⟩ := hc
  have hM := (Finset.card_le_card hA).trans hT
  rw [V.chart hk A hM hq,Nat.add_sub_cancel] at hu
  obtain ⟨a,ha',rfl⟩ := unpack A hu
  have hq' : q < N := hq
  refine ⟨A,hA,hM,ha,a,ha',?_⟩
  exact encode_injOn T n s (lower_inclusion A T hA _ (V.low A hM q hq' ha'))
    (V.low T hT q hq' hi) (encode_carried A T hA a _ hc).symm

end WeightedCube.Carrier.Slot.Profile

end

/-!
# Compatibility on the specified sets of an assignment

These statements expose the sparse chart with its own dependent row
type. The assignment may repeat an observer on distinct labels outside
the permitted size range. No claim about those observations is needed.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    {P : Plan Ω L Γ k α ι} (U : P.Assignment) (x : State Ω L α)

def obs (A : Finset Ω) :=
  samples A (x.refs (U.idx A)) P.n x.center P.p

omit [Fintype Ω] in
theorem degree_of_obs (A : Finset Ω) :
    ∀ i j, degreeOf i (U.obs x A j) ≤ P.n :=
  sample_degree A _ _ _ _ P.hn P.hp

variable (hx : P.Legal x) (h : P.Terminal x) (hc : ∀ i, (P.a i).count ≤ P.width)
    {A T : Finset Ω}

include hx h hc in
theorem agree (hin : A ⊆ T) (hT : T.card ≤ U.limit)
    (t : L) (ht : P.u P.s ≤ P.u t) (f : MvPolynomial (Entry (n := P.n) A) L) :
    norm P.u (aeval (noisy (U.obs x A) t) f) =
    norm P.u (aeval (noisy (U.obs x T ∘ inclusion A T P.n hin) t) f) := by
  have hp (i j : α) (ei : (P.a i).A = A) (ej : (P.a j).A = T) :
      norm P.u (aeval (noisy (samples A (x.refs i) P.n x.center P.p) t) f) =
      norm P.u (aeval (noisy (samples T (x.refs j) P.n x.center P.p ∘
        inclusion A T P.n hin) t) f) := by
    subst A
    subst T
    exact P.terminal_common x i j hx h hc hin t ht f
  exact hp _ _ (U.covers A ((Finset.card_le_card hin).trans hT)) (U.covers T hT)

variable {J : Type} [Fintype J] [DecidableEq J] {B : ℕ} {t : L}
    {v : Basis J L (restrictTotalDegree (Entry (n := P.n) A) L B)}

include hx h hc in
theorem projected (hin : A ⊆ T) (hT : T.card ≤ U.limit)
    (w : Window P.u v (U.obs x A) t) (ht : P.u P.s ≤ P.u w.right) :
    w.Match (U.obs x T ∘ inclusion A T P.n hin) := by
  have hm := ht.trans w.lt.le
  have hl := hm.trans w.gt.le
  exact ⟨fun f _ => (U.agree x hx h hc hin hT _ hl f).ge,
    fun f _ => (U.agree x hx h hc hin hT _ ht f).ge,
    U.agree x hx h hc hin hT _ hm⟩

variable {J' G E H : Type} [Fintype J'] [DecidableEq J'] {B' : ℕ}
    {v' : Basis J' L (restrictTotalDegree (Entry (n := P.n) T) L B')}
    [LinearOrder G] [Field E] [Field H] [Algebra k E] [Algebra E H] [IsAlgClosed H]

include hx h hc in
theorem inherited (hin : A ⊆ T) (hT : T.card ≤ U.limit)
    (w : Window P.u v (U.obs x A) t)
    (w' : Window P.u v' (U.obs x T) t)
    (ht : P.u P.s ≤ P.u w.right) (hd : B ≤ B')
    (key : Name Ω → G) (hkey : Function.Injective key)
    {y : Ω → E} {a : Entry (n := P.n) T → E} {z : Entry (n := P.n) T → H}
    (hy : AlgebraicIndependent k (Sum.elim y a))
    (hz : AlgebraicIndependent E z) :
    letI := rowOrder A P.n key hkey
    letI := rowOrder T P.n key hkey
    ∀ ℓ, ℓ ∉ positions (w.self.plane P.r y H) →
      inclusion A T P.n hin ℓ ∉ positions (w'.self.plane P.r y H) := by
  intro ℓ hℓ
  letI : LinearOrder (Entry (n := P.n) A) := rowOrder A P.n key hkey
  letI : LinearOrder (Entry (n := P.n) T) := rowOrder T P.n key hkey
  have h₁ := U.projected x hx h hc hin hT w ht
  have hy' : AlgebraicIndependent k (Sum.elim y (a ∘ inclusion A T P.n hin)) := by
    have he : Sum.elim y (a ∘ inclusion A T P.n hin) =
        Sum.elim y a ∘ Sum.map id (inclusion A T P.n hin) := by
      funext r
      cases r <;> rfl
    rw [he]
    exact hy.comp _ (Function.injective_id.sumMap (inclusion_injective _ _ _ hin))
  exact Window.nonpivot w'.self (inclusion_strict _ _ P.n key hkey hin) h₁ hd P.r
    hy hy' hy hz hℓ

end WeightedCube.Carrier.Plan.Assignment

end

/-!
# A single mesh for the entire family of observation sets

Only the positive samples are indexed here. Index i of the interval
family is the interior sample with external label i+1. Indices beyond
the last interval are clamped to the last interval.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment

open MvPolynomial Module Weighted.Gauss Slot
open scoped Classical

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}
    (U : P.Assignment)

def testBound (m : ℕ) :=
  (((P.n+1)^m + m) + U.degree m).choose (U.degree m) * U.degree m

abbrev Tests (A : Finset Ω) := supportSet (Entry (n := P.n) A) (U.degree A.card)

def testFintype (A : Finset Ω) : Fintype (U.Tests A) := testFinite _ _

attribute [local instance] testFintype

def standard (A : Finset Ω) :
    Basis (U.Tests A) L (restrictTotalDegree (Entry (n := P.n) A) L (U.degree A.card)) :=
  testBasis L _ _

theorem entry_card (n : ℕ) (A : Finset Ω) :
    Fintype.card (Entry (n := n) A) = (n+1)^A.card + A.card := by
  simp [Entry,Rows,Table.Positions.Box]

theorem testBound_eq (A : Finset Ω) :
    Fintype.card (U.Tests A) * U.degree A.card = U.testBound A.card := by
  rw [← Module.finrank_eq_card_basis (U.standard A),Weighted.Count.finrank_total,entry_card]
  rfl

structure Partition where
  E : Subfield L
  powers : Over E P.p
  centers : ∀ c, P.allowed c → ∀ i, c i ∈ E
  H : ℕ
  cap : ∀ m ≤ U.limit, U.testBound m ≤ H
  ρ : Γ
  discrete : Mesh.Discrete P.u E H.factorial ρ
  pos : 0 < ρ
  small : ρ < 1
  count : ℕ
  nonempty : 0 < count
  edge : ℕ → L
  step : ∀ q ≤ count, P.u (edge q) = ρ ^ (2*(q:ℤ))
  middle : ∀ q < count, P.u (U.scale (q+1)) = ρ ^ (2*(q:ℤ)+1)
  final : edge count = P.s

namespace Partition

variable {U} (M : U.Partition)

def stop (q : ℕ) := min q (M.count-1)

theorem valid (q : ℕ) : M.stop q < M.count := by
  have hn := M.nonempty
  unfold stop
  omega

theorem before {q : ℕ} (h : q < M.count) : M.stop q = q := min_eq_left (by omega)

def scale (q : ℕ) := U.scale (M.stop q + 1)

theorem scale_eq {q : ℕ} (h : q < M.count) : M.scale q = U.scale (q+1) := by
  rw [scale,M.before h]

theorem smaller (p q : ℕ) (h : p < q) (hq : q < M.count) :
    P.u (M.scale q) < P.u (M.scale p) := by
  rw [M.scale_eq hq,M.scale_eq (h.trans hq),M.middle q hq,M.middle p (h.trans hq),
    zpow_lt_zpow_iff_right_of_lt_one₀ M.pos M.small]
  omega

theorem end_le (q : ℕ) (h : q ≤ M.count) :
    P.u P.s ≤ P.u (M.edge q) := by
  rw [← M.final,M.step _ le_rfl,M.step _ h,zpow_le_zpow_iff_right_of_lt_one₀ M.pos M.small]
  omega

theorem step_next (q : ℕ) (h : q < M.count) :
    P.u (M.edge (q+1)) = M.ρ ^ (2*(q:ℤ)+2) := by
  rw [M.step (q+1) h]
  congr 1

def last (K : ℕ) (hK : K ≤ U.limit) : U.LastInterval K where
  E := M.E
  powers := M.powers
  centers := M.centers
  H := M.H
  cap A hA := by
    change (Fintype.card (Entry (n := P.n) A) + _).choose _ * _ ≤ _
    rw [entry_card]
    exact M.cap _ (hA.trans hK)
  ρ := M.ρ
  discrete := M.discrete
  pos := M.pos
  small := M.small
  q := ↑(M.count-1)
  left := M.edge (M.count-1)
  step₁ := M.step _ (Nat.sub_le _ _)
  step₂ := by
    have h := M.nonempty
    have he := M.step_next (M.count-1) (by omega)
    rw [Nat.sub_add_cancel h,M.final] at he
    exact he
  count := M.count
  nonempty := M.nonempty
  middle := by
    have h := M.nonempty
    have he := M.middle (M.count-1) (by omega)
    rw [Nat.sub_add_cancel h] at he
    exact he

end Partition

end WeightedCube.Carrier.Plan.Assignment

end

/-!
# A common family of windows on the actual reference charts

Each window is obtained from the input subfield, coefficient bounds and
the mesh. Its left and right scales agree exactly with the prescribed
boundary scales. The norm on the next left endpoint thus has the same
argument as the norm on the previous right endpoint.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}
    {U : P.Assignment} (M : U.Partition)
    (x : State Ω L α) (hx : P.Legal x)

include hx in
theorem actual (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :
    ∃ w : Window P.u (U.standard A) (U.obs x A) (M.scale q),
      w.left = M.edge (M.stop q) ∧ w.right = M.edge (M.stop q+1) := by
  have hv := M.valid q
  have hc : (∑ j, (U.standard A j).val.totalDegree) ≤ M.H := by
    apply (test_slope L (Entry (n := P.n) A) (U.degree A.card)).trans
    rw [entry_card]
    exact M.cap _ hA
  exact Window.exists_mesh (test_fields M.E _)
    (samples_over A _ _ _ _ M.E M.powers (M.centers _ hx.allowed))
    hc M.discrete M.pos M.small (M.step _ hv.le) (M.middle _ hv) (M.step_next _ hv)

def window (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :=
  (M.actual x hx A hA q).choose

variable {A : Finset Ω} {q : ℕ}

theorem left (hA : A.card ≤ U.limit) (hq : q < M.count) :
    (M.window x hx A hA q).left = M.edge q := by
  exact (M.actual x hx A hA q).choose_spec.1.trans (congrArg M.edge (M.before hq))

theorem right (hA : A.card ≤ U.limit) (hq : q < M.count) :
    (M.window x hx A hA q).right = M.edge (q+1) := by
  exact (M.actual x hx A hA q).choose_spec.2.trans
    (congrArg (fun j => M.edge (j+1)) (M.before hq))

theorem inside (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :
    P.u P.s ≤ P.u (M.window x hx A hA q).right := by
  rw [window,(M.actual x hx A hA q).choose_spec.2]
  exact M.end_le _ (M.valid q)

theorem start :
    P.u (M.edge 0) = 1 := by
  rw [M.step _ (Nat.zero_le _)]
  simp

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# Nonpivots of the actual terminal observations

The common half-step partition fixes the positive samples and their
ordered nonpivots. Constancy across intervals of fixed slope, monotonicity
of the lower count, and inclusion inheritance use the companion window
theorems. The only positional input is the bound placing all pivots in
the lower set.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment

open MvPolynomial Module Weighted.Gauss Weighted.Pivot Slot
open scoped Classical

attribute [local instance] testFintype

structure Independent (Ω k E H : Type) [LinearOrder Ω] [Field k] [Field E] [Field H]
    [Algebra k E] [Algebra E H] (n : ℕ) where
  y : Ω → E
  a : ∀ T : Finset Ω, Entry (n := n) T → E
  z : ∀ T : Finset Ω, Entry (n := n) T → H
  free : ∀ T, AlgebraicIndependent k (Sum.elim y (a T))
  noise : ∀ T, AlgebraicIndependent E (z T)

namespace Partition

variable {Ω L Γ k α ι E H G : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] {P : Plan Ω L Γ k α ι}
    {U : P.Assignment} (M : U.Partition) (x : State Ω L α) (hx : P.Legal x)
    [Field E] [Field H] [Algebra k E] [Algebra E H] [LinearOrder G]
    (D : Independent Ω k E H P.n) (key : Name Ω → G) (hkey : Function.Injective key)
    (s : ℕ)

def plane (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :=
  (M.window x hx A hA q).self.plane P.r D.y H

def pivots (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :=
  letI := rowOrder A P.n key hkey
  positions (M.plane x hx D A hA q)

def nonpivots (A : Finset Ω) (hA : A.card ≤ U.limit) (q : ℕ) :=
  lower A P.n s \ M.pivots x hx D key hkey A hA q

theorem updates (A : Finset Ω) (hA : A.card ≤ U.limit) :
    (Weighted.Falling.Rows.events (M.count-1)
      (fun q => pack A s (M.nonpivots x hx D key hkey s A hA q)) 0).card ≤
      U.testBound A.card := by
  letI := rowOrder A P.n key hkey
  rw [← U.testBound_eq A]
  apply Window.changes (M.window x hx A hA) P.r D.y H (lower A P.n s) (pack A s)
  intro i j hi hj
  exact M.smaller i j hi (by omega)

variable [Fintype Ω] [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H]

def Low : Prop := ∀ A hA q, q < M.count →
  M.pivots x hx D key hkey A hA q ⊆ lower A P.n s

variable (cap : ∀ A : Finset Ω, A.card ≤ U.limit →
    Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (low : M.Low x hx D key hkey s)

include cap low in
theorem trend (A : Finset Ω) (hA : A.card ≤ U.limit) (p q : ℕ)
    (hp : p < M.count) (hq : q ≤ p) :
    (M.nonpivots x hx D key hkey s A hA p).ncard ≤
    (M.nonpivots x hx D key hkey s A hA q).ncard := by
  letI := rowOrder A P.n key hkey
  have hy : AlgebraicIndependent k D.y :=
    (D.free A).comp Sum.inl Sum.inl_injective
  have hr : 1 ≤ Fintype.card (Entry (n := P.n) A) := by
    rw [entry_card]
    exact le_trans (pow_pos (Nat.succ_pos _) _) (Nat.le_add_right _ _)
  apply Window.trend (M.window x hx A hA q) (M.window x hx A hA p)
    P.r hy (D.noise A) hr P.hn (cap A hA) (U.degree_of_obs x A) (lower A P.n s)
    (low A hA q (hq.trans_lt hp)) (low A hA p hp)
  rcases hq.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (M.smaller _ _ h hp).le

variable (ht : P.Terminal x) (hc : ∀ i, (P.a i).count ≤ P.width)
    (hd : Monotone U.degree)

include ht hc hd in
omit [Algebra k H] [IsScalarTower k E H] in
theorem inherited (A T : Finset Ω) (hA : A.card ≤ U.limit) (hT : T.card ≤ U.limit)
    (h : A ⊆ T) (q : ℕ) :
    ∀ i ∈ M.nonpivots x hx D key hkey s A hA q,
      inclusion A T P.n h i ∈ M.nonpivots x hx D key hkey s T hT q := by
  intro i hi
  exact ⟨lower_inclusion A T h _ hi.1,
    U.inherited x hx ht hc h hT (M.window x hx A hA q) (M.window x hx T hT q)
      (M.inside x hx A hA q) (hd (Finset.card_le_card h)) key hkey
      (D.free T) (D.noise T) i hi.2⟩

def profile (cap : ∀ A : Finset Ω, A.card ≤ U.limit →
    Weighted.Chart.testDegree (Fintype.card (Entry (n := P.n) A)) P.n ≤ U.degree A.card)
    (low : M.Low x hx D key hkey s)
    (ht : P.Terminal x) (hc : ∀ i, (P.a i).count ≤ P.width)
    (hd : Monotone U.degree) :
    Slot.Profile Ω P.n s M.count U.limit U.testBound where
  pos := M.nonempty
  rows := M.nonpivots x hx D key hkey s
  low := fun _ _ _ _ _ hi => hi.1
  updates := M.updates x hx D key hkey s
  trend := M.trend x hx D key hkey s cap low
  carry := fun A T hA hT h q _ => M.inherited x hx D key hkey s ht hc hd A T hA hT h q

end Partition
end WeightedCube.Carrier.Plan.Assignment

end
