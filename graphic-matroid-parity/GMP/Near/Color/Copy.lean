import GMP.Near.Geo.Query

/-!
# Historical classes of one local list

Active colors range from 1 through n. Color zero is reserved
for deleted positions. Class sizes include former members, so
moving the smaller side ensures doubling even with deletions.
Counts and members occupy separate scalar addresses.
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Near.Micro GMP.Near.Geo

abbrev Hue := ℕ → ℕ

def slots (n : ℕ) := (n+1)*(n+1)
def slot (n c i : ℕ) := c*(n+1)+i
def mass (n : ℕ) (p : Sparse) (c : ℕ) := Geo.read (p,slot n c 0)
def entry (n : ℕ) (p : Sparse) (c i : ℕ) := Geo.read (p,slot n c (i+1))

structure Classes (n : ℕ) (p : Sparse) (s : Hue) : Prop where
  size : p.size = slots n
  total : ∑ c ∈ Finset.range (n+1), mass n p c = n
  members : ∀ c ≤ n, ∀ t < mass n p c, entry n p c t < n
  bound : ∀ i < n, s i ≤ n
  present : ∀ i < n, 0 < s i → ∃ t < mass n p (s i), entry n p (s i) t = i

variable {p q : Sparse} {n i j a b c t : ℕ} {s u : Hue}

theorem slot_lt (hc : c ≤ n) (hi : i ≤ n) : slot n c i < slots n :=
  Guide.code_lt (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hc)

theorem separated (ne : c ≠ b) (hi : i ≤ n) (ht : t ≤ n) : slot n c i ≠ slot n b t := by
  intro eq
  have h := congrArg (· / (n+1)) eq
  simp only [slot,Guide.code_div _ (Nat.lt_succ_of_le hi),Guide.code_div _ (Nat.lt_succ_of_le ht)] at h
  exact ne h

theorem apart (ne : i ≠ t) : slot n c i ≠ slot n c t := fun eq => ne (Nat.add_left_cancel eq)

theorem Classes.limit (h : Classes n p s) (hc : c ≤ n) : mass n p c ≤ n :=
  (Finset.single_le_sum (f := mass n p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))).trans_eq h.total

theorem Classes.positive (h : Classes n p s) (hi : i < n) (pos : 0 < s i) :
    0 < mass n p (s i) := by
  obtain ⟨_,lt,_⟩ := h.present i hi pos
  exact Nat.zero_lt_of_lt lt

def weight (h m : ℕ) := m*(h+1-Nat.log 2 m)

theorem weight_decrease {h : ℕ} (bound : a+b ≤ 2^h) (le : a ≤ b) (pos : 0 < a) :
    weight h (a+b) + a ≤ weight h a + weight h b := by
  have cap := Nat.log_mono_right (b := 2) bound
  rw [Nat.log_pow Nat.one_lt_two] at cap
  have larger := Nat.log_mono_right (b := 2) (Nat.le_add_left b a)
  have smaller := Nat.log_mono_right (b := 2) (show a*2 ≤ a+b by omega)
  rw [Nat.log_mul_base Nat.one_lt_two pos.ne'] at smaller
  let t := h+1-Nat.log 2 (a+b)
  have la := Nat.mul_le_mul_left a (show t+1 ≤ h+1-Nat.log 2 a by unfold t; omega)
  have lb := Nat.mul_le_mul_left b (show t ≤ h+1-Nat.log 2 b by unfold t; omega)
  rw [Nat.mul_succ] at la
  change (a+b)*t+a ≤ _ + _
  rw [Nat.add_mul]
  unfold weight
  omega

def pending (n : ℕ) (s : Hue) := (Finset.range n).filter (fun i => 0 < s i)
def budget (n h : ℕ) (p : Sparse) := ∑ c ∈ Finset.range (n+1), weight h (mass n p c)
def debt (n h : ℕ) (p : Sparse) (s : Hue) := (pending n s).card + budget n h p

theorem mem_pending : i ∈ pending n s ↔ i < n ∧ 0 < s i := by simp [pending]

theorem Classes.debt_le (g : Classes n p s) (h : ℕ) : debt n h p s ≤ n*(h+2) := by
  have count : (pending n s).card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have c : budget n h p ≤ n*(h+1) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), mass n p i*(h+1) :=
        Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by rw [← Finset.sum_mul,g.total]
  rw [debt,show h+2=h+1+1 by omega,Nat.mul_succ n (h+1)]
  omega

end GMP.Near.Color

/-!
# Changing exactly two class sizes
-/

namespace GMP.Near.Color

open GMP.Cost

def rest (n a b : ℕ) := ((Finset.range (n+1)).erase a).erase b

variable {p q : Sparse} {n h i j a b c t : ℕ} {s u : Hue}

theorem pair_sum (f : ℕ → ℕ) (ha : a ≤ n) (hb : b ≤ n) (ne : a ≠ b) :
    ∑ i ∈ Finset.range (n+1), f i = (rest n a b).sum f + (f a+f b) := by
  have aa : a ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
  have bb : b ∈ (Finset.range (n+1)).erase a :=
    Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩
  rw [← Finset.sum_erase_add _ f aa,← Finset.sum_erase_add _ f bb,rest,Nat.add_assoc,
    Nat.add_comm (f b)]

structure Shift (n : ℕ) (p q : Sparse) (a b : ℕ) : Prop where
  old : a ≤ n
  new : b ≤ n
  ne : a ≠ b
  forget : mass n q a = 0
  add : mass n q b = mass n p a + mass n p b
  keep : ∀ c ≤ n, c ≠ a → c ≠ b → mass n q c = mass n p c

theorem Shift.sum (h : Shift n p q a b) (f : ℕ → ℕ) :
    let r := ∑ i ∈ rest n a b, f (mass n p i)
    (∑ i ∈ Finset.range (n+1), f (mass n q i)) =
      r+(f 0+f (mass n p a+mass n p b)) := by
  have e : (∑ i ∈ rest n a b, f (mass n q i)) =
      ∑ i ∈ rest n a b, f (mass n p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [rest,Finset.mem_erase,Finset.mem_range] at hi
    rw [h.keep i (Nat.le_of_lt_succ hi.2.2) hi.2.1 hi.1]
  rw [pair_sum _ h.old h.new h.ne,h.forget,h.add,e]

theorem Shift.total (h : Shift n p q a b) (g : Classes n p s) :
    ∑ i ∈ Finset.range (n+1), mass n q i = n := by
  have x := h.sum id
  have y := g.total
  rw [pair_sum _ h.old h.new h.ne] at y
  simpa only [id_eq,Nat.zero_add] using x.trans (by simpa only [id_eq,Nat.zero_add] using y)

theorem Classes.pair (g : Classes n p s) (ha : a ≤ n) (hb : b ≤ n) (ne : a ≠ b) :
    mass n p a+mass n p b ≤ n := by
  have eq := g.total
  rw [pair_sum _ ha hb ne] at eq
  exact (Nat.le_add_left _ _).trans_eq eq

theorem Shift.drop (m : Shift n p q a b) (g : Classes n p s) (bound : n ≤ 2^h)
    (smaller : mass n p a ≤ mass n p b) (nonempty : 0 < mass n p a) :
    budget n h q + mass n p a ≤ budget n h p := by
  have dec := weight_decrease ((g.pair m.old m.new m.ne).trans bound) smaller nonempty
  have e := m.sum (weight h)
  have zero : weight h 0 = 0 := by simp [weight]
  simp only [zero,Nat.zero_add] at e
  rw [budget,budget,e,pair_sum _ m.old m.new m.ne,Nat.add_assoc]
  exact Nat.add_le_add_left dec _

def Changed (n : ℕ) (s u : Hue) (a b : ℕ) :=
  ∀ j < n, u j = if s j = a then b else s j

theorem Changed.no_more (m : Changed n s u a b) (pos : 0 < a) :
    (pending n u).card ≤ (pending n s).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨lt,h⟩ := mem_pending.mp hi
  rw [m i lt] at h
  refine mem_pending.mpr ⟨lt,?_⟩
  split at h <;> omega

theorem Shift.less (m : Shift n p q a b) (g : Classes n p s) (bound : n ≤ 2^h)
    (smaller : mass n p a ≤ mass n p b) (nonempty : 0 < mass n p a)
    (recolor : Changed n s u a b) (pos : 0 < a) :
    debt n h q u + mass n p a ≤ debt n h p s := by
  have pay := m.drop g bound smaller nonempty
  have rows := recolor.no_more pos
  unfold debt
  omega

end GMP.Near.Color

namespace GMP.Near.Color

open GMP.Cost

structure Joined (n : ℕ) (p q : Sparse) (a b : ℕ) : Prop extends Shift n p q a b where
  size : q.size = slots n
  move : ∀ i < mass n p a, entry n q b (mass n p b+i) = entry n p a i
  stay : ∀ c ≤ n, ∀ i < mass n p c, entry n q c i = entry n p c i

variable {p q : Sparse} {n h i a b c : ℕ} {s u : Hue}

theorem Joined.covers (d : Joined n p q a b) (hc : c ≤ n) (ne : c ≠ a) :
    mass n p c ≤ mass n q c := by
  by_cases e : c = b
  · subst c
    rw [d.add]
    exact Nat.le_add_left _ _
  exact (d.keep c hc ne e).symm.le

theorem Joined.correct (d : Joined n p q a b) (g : Classes n p s)
    (m : Changed n s u a b) (ha : 0 < a) : Classes n q u := by
  refine ⟨d.size,d.toShift.total g,?_,?_,?_⟩
  · intro c hc t ht
    by_cases lt : t < mass n p c
    · rw [d.stay c hc t lt]
      exact g.members c hc _ lt
    by_cases e : c = a
    · subst c; rw [d.forget] at ht; omega
    by_cases k : c = b
    · subst c
      rw [d.add] at ht
      have low : t-mass n p b < mass n p a := by omega
      have eq := d.move _ low
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at eq
      rw [eq]
      exact g.members _ d.old _ low
    rw [d.keep c hc e k] at ht
    exact (lt ht).elim
  · intro j hj
    rw [m j hj]
    split
    · exact d.new
    exact g.bound _ hj
  intro j hj pos
  rw [m j hj] at pos ⊢
  split at pos
  next eq =>
    rw [ite_eq_left eq]
    obtain ⟨t,lt,hit⟩ := g.present j hj (by rw [eq]; exact ha)
    rw [eq] at lt hit
    refine ⟨mass n p b+t,?_,(d.move _ lt).trans hit⟩
    rw [d.add]
    omega
  next ne =>
    rw [ite_eq_right ne]
    obtain ⟨t,lt,hit⟩ := g.present j hj pos
    exact ⟨t,lt.trans_le (d.covers (g.bound j hj) ne),(d.stay _ (g.bound j hj) t lt).trans hit⟩

def Erase (n : ℕ) (s u : Hue) (i : ℕ) :=
  ∀ j < n, u j = if j = i then 0 else s j

theorem Erase.correct (e : Erase n s u i) (g : Classes n p s) : Classes n p u := by
  refine ⟨g.size,g.total,g.members,?_,?_⟩
  · intro j hj
    rw [e j hj]
    split
    · exact Nat.zero_le _
    exact g.bound _ hj
  intro j hj pos
  rw [e j hj] at pos ⊢
  split at pos
  · omega
  next ne => rw [ite_eq_right ne]; exact g.present _ hj pos

theorem Erase.less (e : Erase n s u i) (hi : i < n) (pos : 0 < s i) :
    debt n h p u < debt n h p s := by
  have sub : pending n u ⊆ pending n s := by
    intro j hj
    obtain ⟨lt,z⟩ := mem_pending.mp hj
    rw [e j lt] at z
    refine mem_pending.mpr ⟨lt,?_⟩
    split at z <;> omega
  have out : i ∉ pending n u := by
    rw [mem_pending,e i hi,ite_eq_left rfl]
    omega
  have smaller := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨i,mem_pending.mpr ⟨hi,pos⟩,out⟩)
  exact Nat.add_lt_add_right smaller _

end GMP.Near.Color

/-!
# Copying the source class before changing the two counters

The original source and destination remain readable throughout
the loop. The capacity bound follows from the sum of the two
historical sizes.
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Near.Geo

def addEntry (n : ℕ) (p : Sparse) (c i j : ℕ) := put p (slot n c (i+1)) j
def setMass (n : ℕ) (p : Sparse) (c m : ℕ) := put p (slot n c 0) m

variable {p q : Sparse} {n h i j a b k c t : ℕ} {s : Hue}

@[simp] theorem sizeEntry : (addEntry n p c i j).size = p.size := put_size .. 
@[simp] theorem sizeMass : (setMass n p c i).size = p.size := put_size ..

theorem entry_hit (sz : p.size = slots n) (hc : c ≤ n) (hi : i < n) :
    entry n (addEntry n p c i j) c i = j := by
  apply put_at
  rw [sz]
  exact slot_lt hc hi

theorem entry_keep (hi : i < n) (ht : t < n) (ne : c ≠ b ∨ i ≠ t) :
    entry n (addEntry n p c i j) b t = entry n p b t := by
  apply outside
  by_cases same : c = b
  · subst c
    exact apart (mt Nat.succ.inj (ne.resolve_left (not_not.mpr rfl)))
  exact separated same hi ht

theorem entry_mass (hi : i < n) :
    mass n (addEntry n p c i j) b = mass n p b := by
  apply outside
  by_cases same : c = b
  · subst c; exact apart (Nat.succ_ne_zero _)
  exact separated same hi (Nat.zero_le _)

theorem mass_hit (sz : p.size = slots n) (hc : c ≤ n) :
    mass n (setMass n p c i) c = i := by
  apply put_at
  rw [sz]
  exact slot_lt hc (Nat.zero_le _)

theorem mass_keep (ne : c ≠ b) :
    mass n (setMass n p c i) b = mass n p b :=
  outside (separated ne (Nat.zero_le _) (Nat.zero_le _)) _

theorem mass_entry (ht : t < n) :
    entry n (setMass n p c i) b t = entry n p b t := by
  apply outside
  by_cases same : c = b
  · subst c; exact apart (Nat.zero_ne_add_one _)
  exact separated same (Nat.zero_le _) ht

structure Copied (n : ℕ) (p q : Sparse) (a b k : ℕ) : Prop where
  size : q.size = slots n
  counts : ∀ c, mass n q c = mass n p c
  keep : ∀ c ≤ n, ∀ i < mass n p c, entry n q c i = entry n p c i
  moved : ∀ i < k, entry n q b (mass n p b+i) = entry n p a i

theorem Copied.start (g : Classes n p s) (a b : ℕ) : Copied n p p a b 0 :=
  ⟨g.size,fun _ => rfl,fun _ _ _ _ => rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem Copied.next (g : Classes n p s) (copied : Copied n p q a b k)
    (ha : a ≤ n) (hb : b ≤ n) (ne : a ≠ b) (hk : k < mass n p a) :
    Copied n p (addEntry n q b (mass n p b+k) (entry n p a k)) a b (k+1) := by
  have fit := g.pair ha hb ne
  have low : mass n p b+k < n := by omega
  refine ⟨sizeEntry.trans copied.size,fun _ => (entry_mass low).trans (copied.counts _),?_,?_⟩
  · intro c hc i hi
    have diff : b ≠ c ∨ mass n p b+k ≠ i := by
      by_cases same : b = c
      · subst c; exact Or.inr (by omega)
      exact Or.inl same
    exact (entry_keep low (hi.trans_le (g.limit hc)) diff).trans (copied.keep _ hc _ hi)
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact entry_hit copied.size hb low
  exact (entry_keep low (by omega : mass n p b+i < n) (Or.inr (by omega))).trans
    (copied.moved i lt)

def finish (n a b x y : ℕ) (p : Sparse) := setMass n (setMass n p a 0) b (x+y)

theorem Copied.done (g : Classes n p s) (copied : Copied n p q a b (mass n p a))
    (ha : a ≤ n) (hb : b ≤ n) (ne : a ≠ b) :
    Joined n p (finish n a b (mass n p a) (mass n p b) q) a b := by
  have fit := g.pair ha hb ne
  unfold finish
  refine ⟨⟨ha,hb,ne,?_,?_,?_⟩,by simp [copied.size],?_,?_⟩
  · rw [mass_keep ne.symm,mass_hit copied.size ha]
  · exact mass_hit (sizeMass.trans copied.size) hb
  · intro c _ x y
    rw [mass_keep y.symm,mass_keep x.symm,copied.counts]
  · intro i hi
    have lt : mass n p b+i < n := by omega
    rw [mass_entry lt,mass_entry lt,copied.moved _ hi]
  intro c hc i hi
  have lt := hi.trans_le (g.limit hc)
  rw [mass_entry lt,mass_entry lt,copied.keep c hc i hi]

end GMP.Near.Color
