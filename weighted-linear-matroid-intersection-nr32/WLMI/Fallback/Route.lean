import WLMI.Fallback.Scan

/-!
# Factored relaxation in the exchange graph

An arc i → j with label e represents two arcs through the column e.
First minimize over i for each column, then minimize over e for each j.
The intermediate array is shared by all target rows.
-/
noncomputable section
namespace WLMI

abbrev Dist (r : ℕ) := Fin r → Option Key
abbrev Prev (r n : ℕ) := Fin r → Option (Fin r × Fin n)
abbrev Tree (r n : ℕ) := Dist r × Dist r × Prev r n
abbrev Edge (r n : ℕ) := Fin r × Fin r × Fin n

variable {K : Type} [Field K] {r n : ℕ}

def slack (w : Wt n) (p : Prices r) (i j : Fin r) (e : Fin n) : Key :=
  price (p.1 i) + (price (p.2 j) - bid (w e))

theorem slack_pos {w : Wt n} {p : Prices r} {S : Pair K r n} {l m : ℝ}
    (hd : Dual S w p l m) {i j : Fin r} {e : Fin n} (h : Arc S i j e) :
    0 < slack w p i j e := by
  have ht := hd.bound i j e h
  apply Prod.Lex.lt_iff.mpr
  change 0 < p.1 i + (p.2 j - w e) ∨
    0 = p.1 i + (p.2 j - w e) ∧ (0:ℤ) < 0 + (0 - -1)
  rcases ht.lt_or_eq with h'|h'
  · left; linarith
  · right; constructor <;> linarith

def OpenEdge (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n)
    (v : Key × Edge r n) : Prop :=
  let j := v.2.1
  let i := v.2.2.1
  let e := v.2.2.2
  Arc S i j e ∧ d.2.1 j = none ∧
    ∃ t, d.1 i = some t ∧ v.1 = t + slack w p i j e

variable [DecidableEq K]

def offerA (A : Tab K r n) (x : Wt r) (d : Dist r) (e : Fin n) (i : Fin r) :
    Cand (Fin r) :=
  if A i e = 0 then none else (d i).map fun t => (t + price (x i), i)

def atColumn (A : Tab K r n) (x : Wt r) (d : Dist r) (e : Fin n) :=
  scan (offerA A x d e)

def offerB (B : Tab K r n) (w : Wt n) (y : Wt r) (q : Fin n → Cand (Fin r))
    (j : Fin r) (e : Fin n) : Cand (Edge r n) :=
  if B j e = 0 then none else (q e).map fun z =>
    (z.1 + (price (y j) - bid (w e)), j, z.2, e)

def atRow (B : Tab K r n) (w : Wt n) (y : Wt r) (db : Dist r) (q : Fin n → Cand (Fin r))
    (j : Fin r) : Cand (Edge r n) :=
  if db j = none then scan (offerB B w y q j) else none

def cheapest (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n) : Cand (Edge r n) :=
  let q := atColumn S.1.1 p.1 d.1
  scan (atRow S.2.1 w p.2 d.2.1 q)

variable {S : Pair K r n} {w : Wt n} {p : Prices r} {d : Tree r n}

theorem cheapest_mem {z : Key × Edge r n} (h : cheapest S w p d = some z) :
    OpenEdge S w p d z := by
  unfold cheapest at h
  obtain ⟨j,hj⟩ := scan_mem h
  unfold atRow at hj
  split at hj
  · rename_i hj'
    obtain ⟨e,he⟩ := scan_mem hj
    unfold offerB at he
    split at he
    · contradiction
    rename_i hb
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨i,hi⟩ := scan_mem hv
    unfold offerA at hi
    split at hi
    · contradiction
    rename_i ha
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨⟨ha,hb⟩, hj', t, ht, add_assoc ..⟩
  · contradiction

theorem cheapest_le {i j : Fin r} {e : Fin n} {t : Key}
    (ha : Arc S i j e) (hda : d.1 i = some t) (hdb : d.2.1 j = none) :
    ∃ z, cheapest S w p d = some z ∧ z.1 ≤ t + slack w p i j e := by
  have hua : offerA S.1.1 p.1 d.1 e i = some (t + price (p.1 i),i) := by
    simp [offerA,ha.1,hda]
  obtain ⟨u,hu,hle⟩ := scan_le hua
  let q := atColumn S.1.1 p.1 d.1
  change q e = some u at hu
  have hub : offerB S.2.1 w p.2 q j e =
      some (u.1 + (price (p.2 j) - bid (w e)), j, u.2, e) := by
    simp [offerB,ha.2,hu]
  obtain ⟨v,hv,hv'⟩ := scan_le hub
  have hr : atRow S.2.1 w p.2 d.2.1 q j = some v := by simp [atRow,hdb,hv]
  obtain ⟨z,hz,hz'⟩ := scan_le hr
  refine ⟨z,hz,hz'.trans (hv'.trans ?_)⟩
  rw [slack, ← add_assoc]
  exact add_le_add_left hle _

theorem cheapest_min {i j : Fin r} {e : Fin n} {t : Key} {z : Key × Edge r n}
    (h : cheapest S w p d = some z)
    (ha : Arc S i j e) (hda : d.1 i = some t) (hdb : d.2.1 j = none) :
    z.1 ≤ t + slack w p i j e := by
  obtain ⟨z',hz',hl⟩ := cheapest_le (w := w) (p := p) ha hda hdb
  rwa [← Option.some.inj (h.symm.trans hz') ] at hl

/-- The tie order of an implementing data structure may vary. -/
structure Cheapest (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n)
    (z : Key × Edge r n) : Prop where
  mem : OpenEdge S w p d z
  lower : ∀ {i j : Fin r} {e : Fin n} {t : Key}, Arc S i j e → d.1 i = some t →
    d.2.1 j = none → z.1 ≤ t + slack w p i j e

theorem optimal_edge {z : Key × Edge r n} (h : cheapest S w p d = some z) :
    Cheapest S w p d z :=
  ⟨cheapest_mem h, fun ha hi hj => cheapest_min h ha hi hj⟩

end WLMI
end

/-!
# A label-setting search

The integer component of a distance counts exchange steps. It gives
a second, strict order even along zero real-cost arcs. Finite B labels
store predecessors. The bounds below also cover empty ground sets.
-/
noncomputable section
namespace WLMI
open Finset Function

variable {K : Type} [Field K] {r n : ℕ}

/-- Number of rows that have yet to be settled on side B. -/
def unseen (d : Tree r n) := (univ.filter fun j => d.2.1 j = none).card

def initial (a : Lab r n) : Tree r n :=
  (fun i => if a i = none then some 0 else none, fun _ => none, fun _ => none)

def setB (d : Tree r n) (j : Fin r) (t : Key) (i : Fin r) (e : Fin n) : Tree r n :=
  (d.1, update d.2.1 j (some t), update d.2.2 j (some (i,e)))

def extend (d : Tree r n) (j : Fin r) (t : Key) (i : Fin r) (e : Fin n) (u : Fin r) :
    Tree r n := (update d.1 u (some t), (setB d j t i e).2)

structure SearchOK (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n) : Prop where
  src : ∀ u, S.1.2 u = none → d.1 u = some 0
  dst : ∀ v, S.2.2 v = none → d.2.1 v = none
  same : ∀ u v f, Matched S u v f → d.1 u = d.2.1 v
  nn : ∀ u t, d.1 u = some t → 0 ≤ t
  ht : ∀ u t, d.1 u = some t → 0 ≤ hops t ∧ hops t + (unseen d : ℤ) ≤ r
  path : ∀ j t, d.2.1 j = some t → ∃ i e s, d.2.2 j = some (i,e) ∧
    d.1 i = some s ∧ Arc S i j e ∧ t = s + slack w p i j e
  closed : ∀ i j e s t, Arc S i j e → d.1 i = some s → d.2.1 j = some t →
    t ≤ s + slack w p i j e
  ahead : ∀ i j e s u t, Arc S i j e → d.1 i = some s → d.2.1 j = none →
    d.1 u = some t → t ≤ s + slack w p i j e

variable {S : Pair K r n} {w : Wt n} {p : Prices r} {d : Tree r n}
  {D F : Tab K r n} {l m : ℝ}

/-- The distance proof needs only nonnegative arc lengths. -/
def NonnegSlack (S : Pair K r n) (w : Wt n) (p : Prices r) : Prop :=
  ∀ ⦃i j e⦄, Arc S i j e → 0 < slack w p i j e

theorem Dual.nonnegSlack (hd : Dual S w p l m) : NonnegSlack S w p :=
  fun _ _ _ ha => slack_pos hd ha

theorem initial_of_nonneg (hd : NonnegSlack S w p) : SearchOK S w p (initial S.1.2) := by
  constructor
  · intro i hi; simp [initial,hi]
  · exact fun _ _ => rfl
  · intro u v f h; simp [initial,h.1]
  · intro u t h
    simp [initial] at h
    exact le_of_eq h.2
  · intro u t h
    simp [initial] at h
    simp [← h.2, unseen, initial]
  · simp [initial]
  · simp [initial]
  · intro i j e s u t ha hi _ hu
    simp [initial] at hi hu
    rw [← hi.2, ← hu.2]
    exact le_add_of_nonneg_right (hd ha).le

theorem search_initial (hd : Dual S w p l m) : SearchOK S w p (initial S.1.2) :=
  initial_of_nonneg hd.nonnegSlack

theorem unseen_extend {j i u : Fin r} {t : Key} {e : Fin n} (h : d.2.1 j = none) :
    unseen (extend d j t i e u) + 1 = unseen d := by
  let s := univ.filter fun k => d.2.1 k = none
  have he : (univ.filter fun k => (extend d j t i e u).2.1 k = none) = s.erase j := by
    ext k
    rw [mem_filter]
    by_cases hk : k = j
    · simp [hk,extend,setB]
    · simp [s,extend,setB,hk]
  rw [unseen, he]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ j, h⟩ : j ∈ s)

theorem SearchOK.path_old (hs : SearchOK S w p d) {j v u i : Fin r} {f e : Fin n}
    {t z : Key} (hj : d.2.1 j = none) (hu : Matched S u j f) (hv : d.2.1 v = some z) :
    ∃ a b s, (extend d j t i e u).2.2 v = some (a,b) ∧
    (extend d j t i e u).1 a = some s ∧ Arc S a v b ∧ z = s + slack w p a v b := by
  obtain ⟨a,b,s,hprev,ha,hab,hz⟩ := hs.path _ _ hv
  have hvj : v ≠ j := fun he => by subst v; simp [hj] at hv
  have hau : a ≠ u := fun he => by subst a; rw [hs.same _ _ _ hu,hj] at ha; contradiction
  exact ⟨a,b,s,by simpa [extend,setB,hvj] using hprev, by simpa [extend,hau] using ha,hab,hz⟩

variable [DecidableEq K]

omit [DecidableEq K] in
theorem SearchOK.extend_nonneg (hs : SearchOK S w p d) (hv : Valid D F S) (hd : NonnegSlack S w p)
    {j i u : Fin r} {f e : Fin n} {t : Key}
    (hc : Cheapest S w p d (t,j,i,e)) (hu : Matched S u j f) :
    SearchOK S w p (extend d j t i e u) := by
  obtain ⟨ha,hj,s,hi,ht⟩ := hc.mem
  change Arc S i j e at ha
  change d.2.1 j = none at hj
  change d.1 i = some s at hi
  change t = s + slack w p i j e at ht
  have un : d.1 u = none := (hs.same _ _ _ hu).trans hj
  have n₀ : 0 ≤ t := ht.symm ▸ add_nonneg (hs.nn _ _ hi) (hd ha).le
  have all_le : ∀ a z, d.1 a = some z → z ≤ t :=
    fun a z hz => ht.symm ▸ hs.ahead i j e s a z ha hi hj hz
  have b_le : ∀ v z, d.2.1 v = some z → z ≤ t := by
    intro v z hz
    cases hf : S.2.2 v with
    | none => rw [hs.dst _ hf] at hz; contradiction
    | some g =>
      obtain ⟨a,hg⟩ := hv.back hf
      exact all_le a z ((hs.same _ _ g ⟨hg,hf⟩).trans hz)
  have ht' := hs.ht _ _ hi
  have hu' := unseen_extend (t := t) (i := i) (u := u) (e := e) hj
  have ht'' : hops t = hops s + 1 := by rw [ht]; simp [slack]
  have hiu : i ≠ u := by rintro rfl; rw [un] at hi; contradiction
  constructor
  · intro a h
    have hne : a ≠ u := by rintro rfl; rw [hu.1] at h; contradiction
    simpa [extend,hne] using hs.src a h
  · intro v h
    have hne : v ≠ j := by rintro rfl; rw [hu.2] at h; contradiction
    simpa [extend,setB,hne] using hs.dst v h
  · intro a v g h
    have hiff : a = u ↔ v = j := by
      constructor
      · rintro rfl
        have hg := Option.some.inj (h.1.symm.trans hu.1)
        subst g; exact hv.bb.unique h.2 hu.2
      · rintro rfl
        have hg := Option.some.inj (h.2.symm.trans hu.2)
        subst g; exact hv.ba.unique h.1 hu.1
    by_cases he : a = u
    · simp [extend,setB,he,hiff.mp he]
    · simpa [extend,setB,he,mt hiff.mpr he] using hs.same _ _ _ h
  · intro a z haz
    by_cases he : a = u
    · simp [extend,he] at haz; exact haz ▸ n₀
    · exact hs.nn a z (by simpa [extend,he] using haz)
  · intro a z haz
    by_cases he : a = u
    · simp [extend,he] at haz; rw [← haz]; omega
    · have h := hs.ht a z (by simpa [extend,he] using haz)
      omega
  · intro v z hz
    by_cases he : v = j
    · subst v
      simp [extend,setB] at hz
      exact ⟨i,e,s, by simp [extend,setB], by simpa [extend,hiu] using hi, ha, hz.symm.trans ht⟩
    · exact hs.path_old hj hu (by simpa [extend,setB,he] using hz)
  · intro a v g b c hag hab hvc
    have cv : c ≤ t := by
      by_cases he : v = j
      · simp [extend,setB,he] at hvc; exact le_of_eq hvc.symm
      · exact b_le v c (by simpa [extend,setB,he] using hvc)
    by_cases he : a = u
    · simp [extend,he] at hab
      exact cv.trans (hab ▸ le_add_of_nonneg_right (hd hag).le)
    have hab' : d.1 a = some b := by simpa [extend,he] using hab
    by_cases hne : v = j
    · subst v; simp [extend,setB] at hvc
      exact cv.trans (hc.lower hag hab' hj)
    · exact hs.closed _ _ _ _ _ hag hab' (by simpa [extend,setB,hne] using hvc)
  · intro a v g b a' c hag hab hvn hac
    have hne : v ≠ j := by rintro rfl; simp [extend,setB] at hvn
    have hvn' : d.2.1 v = none := by simpa [extend,setB,hne] using hvn
    have ca : c ≤ t := by
      by_cases he : a' = u
      · simp [extend,he] at hac; exact le_of_eq hac.symm
      · exact all_le a' c (by simpa [extend,he] using hac)
    apply ca.trans
    by_cases he : a = u
    · simp [extend,he] at hab
      rw [hab]
      exact le_add_of_nonneg_right (hd hag).le
    · exact hc.lower hag (by simpa [extend,he] using hab) hvn'

omit [DecidableEq K] in
theorem SearchOK.extend_ok (hs : SearchOK S w p d) (hv : Valid D F S) (hd : Dual S w p l m)
    {j i u : Fin r} {f e : Fin n} {t : Key}
    (hc : Cheapest S w p d (t,j,i,e)) (hu : Matched S u j f) :
    SearchOK S w p (extend d j t i e u) :=
  hs.extend_nonneg hv hd.nonnegSlack hc hu

end WLMI
end

/-!
# Search exits

A failed scan produces a cardinality certificate. A successful one
produces real prices and a strictly ordered path of tight exchanges.
The lifted prices, path and dual proofs are ghost data only.
-/
noncomputable section
namespace WLMI
open Finset Function
variable {K : Type} [Field K] {r n : ℕ}
  {S : Pair K r n} {w : Wt n} {p : Prices r} {d : Tree r n}
  {D F : Tab K r n} {l m : ℝ}

abbrev KP (r : ℕ) := (Fin r → Key) × (Fin r → Key)
def realPrices (q : KP r) : Prices r := (fun i => real (q.1 i), fun j => real (q.2 j))
def liftPrices (p : Prices r) (d : Tree r n) (z : Key) : KP r :=
  (fun i => price (p.1 i) + (d.1 i).getD z - z,
   fun j => price (p.2 j) + (z - (d.2.1 j).getD z))

def Bounded (S : Pair K r n) (w : Wt n) (q : KP r) : Prop :=
  ∀ i j e, Arc S i j e → bid (w e) ≤ q.1 i + q.2 j

def Tight (S : Pair K r n) (w : Wt n) (q : KP r) (i j : Fin r) (e : Fin n) : Prop :=
  Arc S i j e ∧ bid (w e) = q.1 i + q.2 j

/-- A reverse path in the predecessor array. The first B row may be empty. -/
inductive Trail (S : Pair K r n) (w : Wt n) (q : KP r) (pr : Prev r n) : Fin r → ℕ → Prop
  | last {i j e} (hp : pr j = some (i,e)) (ht : Tight S w q i j e)
      (hi : S.1.2 i = none) : Trail S w q pr j 1
  | more {i j e u f k} (hp : pr j = some (i,e)) (ht : Tight S w q i j e)
      (hm : Matched S i u f) (hv : hops (q.1 i) + hops (q.2 u) = 0)
      (tail : Trail S w q pr u k) : Trail S w q pr j (k+1)

variable {q : KP r} {pr : Prev r n} {i j : Fin r} {e : Fin n} {z : Key}

theorem Tight.hop (ht : Tight S w q i j e) : -1 = hops (q.1 i) + hops (q.2 j) := by
  simpa using congrArg hops ht.2

theorem Tight.weight (ht : Tight S w q i j e) :
    w e = real (q.1 i) + real (q.2 j) := by
  simpa using congrArg real ht.2

theorem Bounded.weight (hb : Bounded S w q) (h : Arc S i j e) :
    w e ≤ real (q.1 i) + real (q.2 j) := by
  simpa using real_mono (hb _ _ _ h)

/-- If the frontier is empty, every column can use only a non-source row
on the left or a reached row on the right. -/
theorem SearchOK.cut [DecidableEq K] (hs : SearchOK S w p d)
    (hv : Valid D F S) (hc : cheapest S w p d = none) :
    ∀ s, Common D F s → s.card ≤ (picked S.1.2).card := by
  let x : Wt r := fun u => if d.1 u = none then 1 else 0
  let y : Wt r := fun v => if d.2.1 v = none then 0 else 1
  suffices Dual S (fun _ => 1) (x,y) 0 0 from fun _ h => this.max_card hv h
  constructor
  · intro a b f ha
    cases h : d.1 a with
    | none => simp [x,y,h]; split <;> norm_num
    | some t =>
      have hn : d.2.1 b ≠ none := by
        intro hb
        obtain ⟨v,hv',_⟩ := cheapest_le (w := w) (p := p) ha h hb
        rw [hc] at hv'; contradiction
      simp [x,y,h,hn]
  · intro a b f hm
    simp [x,y,hs.same a b f hm]
    split <;> simp
  · constructor
    · intro a; dsimp [x]; split <;> norm_num
    · intro a ha; simp [x,hs.src _ ha]
  · constructor
    · intro b; dsimp [y]; split <;> norm_num
    · intro b hb; simp [y,hs.dst _ hb]

theorem SearchOK.trail (hs : SearchOK S w p d) (hv : Valid D F S)
    {v : Fin r} {t : Key} (ht : d.2.1 v = some t) :
    ∃ k, Trail S w (liftPrices p d z) d.2.2 v k ∧ (k:ℤ) = hops t := by
  suffices ∀ a : ℕ, ∀ b t, d.2.1 b = some t → hops t ≤ a →
      ∃ k, Trail S w (liftPrices p d z) d.2.2 b k ∧ (k:ℤ) = hops t by
    exact this (hops t).toNat v t ht (Int.self_le_toNat _)
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b t hb hta
    obtain ⟨u,f,s,hpr,hu,harc,he⟩ := hs.path _ _ hb
    have hop : hops t = hops s + 1 := by rw [he]; simp [slack]
    have hu0 := (hs.ht _ _ hu).1
    have tight : Tight S w (liftPrices p d z) u b f := by
      refine ⟨harc, ?_⟩
      simp only [liftPrices,hu,hb,Option.getD_some,he,slack]
      abel
    cases hsel : S.1.2 u with
    | none =>
      have h0 := Option.some.inj (hu.symm.trans (hs.src u hsel))
      rw [h0,hops_zero] at hop
      exact ⟨1,.last hpr tight hsel, by omega⟩
    | some g =>
      obtain ⟨v',hv'⟩ := hv.mate hsel
      have hmatch : Matched S u v' g := ⟨hsel,hv'⟩
      have hvd := (hs.same _ _ _ hmatch).symm.trans hu
      obtain ⟨k,hk,hk'⟩ := ih (hops s).toNat (by omega) v' s hvd (by omega)
      have hsum : hops ((liftPrices p d z).1 u) + hops ((liftPrices p d z).2 v') = 0 := by
        simp [liftPrices,hu,hvd]
      exact ⟨k+1,.more hpr tight hmatch hsum hk,by omega⟩

theorem lift_matched (hs : SearchOK S w p d) {a b : Fin r} {f : Fin n}
    (hm : Matched S a b f) :
    (liftPrices p d z).1 a + (liftPrices p d z).2 b = price (p.1 a) + price (p.2 b) := by
  simp only [liftPrices, hs.same _ _ _ hm]
  abel

theorem lift_tight {v u : Fin r} {f : Fin n} {t : Key}
    (ha : Arc S u v f) (hu : d.1 u = some t) (hv : d.2.1 v = none)
    (hz : z = t + slack w p u v f) :
    Tight S w (liftPrices p d z) u v f := by
  refine ⟨ha, ?_⟩
  simp only [liftPrices,hu,hv,Option.getD_some,Option.getD_none,hz,slack]
  abel

theorem SearchOK.route (hs : SearchOK S w p d) (hv : Valid D F S)
    (hedge : OpenEdge S w p d (z,j,i,e)) (hj : S.2.2 j = none) :
    ∃ k, k ≤ r+1 ∧ Trail S w (liftPrices p d z) (setB d j z i e).2.2 j k := by
  obtain ⟨ha,hjb,s,hi,hz⟩ := hedge
  change d.1 i = some s at hi
  change d.2.1 j = none at hjb
  change z = s + slack w p i j e at hz
  have ht := lift_tight ha hi hjb hz
  have hp : (setB d j z i e).2.2 j = some (i,e) := by simp [setB]
  cases hi' : S.1.2 i with
  | none => exact ⟨1,by omega,.last hp ht hi'⟩
  | some f =>
    obtain ⟨v,hv'⟩ := hv.mate hi'
    have hm : Matched S i v f := ⟨hi',hv'⟩
    have hvd := (hs.same _ _ _ hm).symm.trans hi
    obtain ⟨k,hk,hk'⟩ := hs.trail (z := z) hv hvd
    have hsum : hops ((liftPrices p d z).1 i) + hops ((liftPrices p d z).2 v) = 0 := by
      simp [liftPrices,hi,hvd]
    have changePr : ∀ {b c}, Trail S w (liftPrices p d z) d.2.2 b c →
        S.2.2 b ≠ none → Trail S w (liftPrices p d z) (setB d j z i e).2.2 b c := by
      intro b c h
      induction h with
      | @last a b g hpr ht hf =>
        intro hb
        have hn : b ≠ j := by rintro rfl; contradiction
        exact .last (by simpa [setB,hn] using hpr) ht hf
      | @more a b g u f k hpr ht hm hv _ ih =>
        intro hb
        have hn : b ≠ j := by rintro rfl; contradiction
        exact .more (by simpa [setB,hn] using hpr) ht hm hv (ih (by simp [hm.2]))
    have hh := hs.ht _ _ hi
    exact ⟨k+1,by omega,.more hp ht hm hsum (changePr hk (by simp [hv']))⟩

end WLMI
end
