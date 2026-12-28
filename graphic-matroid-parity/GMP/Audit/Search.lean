import GMP.Time.Search.AmortCatalog

/-!
# Scalar fields and address bounds in the ordered search

`relations` bounds the lengths and construction cost of all three copies
of the relation table. The bounds apply to every stored sheet. In
particular, `inspect` gives the in-bounds address, semantics and scalar
sizes of a lookup. `masks` treats the separate catalog and selector rows.

`dictionary` and `dictionary_size` count all levels and both reserved
spans in a predecessor map. `relay` bounds the mixed-radix representation
of the relay identifiers, and `layout` relates the parameter calculation
to the capacities of the sparse arrays and the daily sorting passes.
-/

namespace GMP.Search.Audit

open GMP.Cost GMP.Queries.Digit GMP.Search.Schedule
open GMP.Search.Dials GMP.Search.Geometry GMP.Search.Wire

variable {n m k a b i j : ℕ}

/-! ## Every field of the nine packed relations -/

def FieldBound (k : ℕ) (v : Mini.Lane) :=
  v.1 = Mini.limit k ∧ v.2.1 < Mini.limit k ∧ v.2.2 ≤ Mini.width k

def BlockBound (k : ℕ) (w : Mini.Block) :=
  FieldBound k w.1 ∧ FieldBound k w.2.1 ∧ FieldBound k w.2.2

def SheetBound (k : ℕ) (s : Mini.Sheet) :=
  BlockBound k s.1 ∧ BlockBound k s.2.1 ∧ BlockBound k s.2.2

theorem lane {p : ℕ → Prop} {v : Mini.Lane} (h : Mini.Content p (Mini.width k) v) :
    FieldBound k v := by
  refine ⟨h.factor,h.valid,?_⟩
  rcases Nat.eq_zero_or_pos v.2.2 with hz | hp
  · exact hz.le.trans (Nat.zero_le _)
  have := (h.chosen hp.ne').1
  omega

theorem block {r s t : Mini.Rel} {w : Mini.Block} (h : Mini.Works3 k r s t w) :
    BlockBound k w := ⟨lane h.first,lane h.second,lane h.third⟩

theorem sheet {w : Mini.Sheet} (h : Mini.Encoded k a b w) : SheetBound k w :=
  ⟨block h.boolean,block h.multiply,block h.order⟩

def Covers (k : ℕ) (t : Mini.Kit) :=
  t.2.size = Mini.amount k ∧ Mini.Kit.Valid k t ∧
  ∀ i, i < t.2.size → SheetBound k (t.2[i]?.getD Mini.none)

private theorem size (k : ℕ) :
    (Mini.prepare k).1.2.size = Mini.amount k := by
  simp only [Mini.prepare,Cost.bind,Cost.frame,Cost.mul,Mini.radix_eq,Cost.table_size]
  rfl

theorem covers (k : ℕ) : Covers k (Mini.prepare k).1 := by
  have h := (Mini.prepare_spec k).1
  refine ⟨size k,h,?_⟩
  intro i hi
  rw [size] at hi
  obtain ⟨hx,hy,e⟩ := Mini.coordinates (k := Mini.limit k) hi
  have spec := h.read _ hx _ hy
  rw [e] at spec
  exact sheet spec

set_option exponentiation.threshold 2048 in
theorem local_capacity (hn : 0 < n) :
    Mini.amount (slots n) < 4*2^2048*n := by
  rw [Mini.amount,Mini.limit,← pow_add]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Amort.digits hn)).trans_lt ?_
  rw [pow_add,mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (Amort.power_upper hn) (Nat.two_pow_pos _)

/-! ## Three independent relation tables, including all preprocessing -/

private theorem square (hn : 0 < n) : Compact n n :=
  ⟨hn,hn,by omega,Nat.le_self_pow (by decide) _⟩

attribute [local irreducible] Mini.prepare

theorem copies (k : ℕ) :
    (Forge.kits k).1 = ((Mini.prepare k).1,(Mini.prepare k).1,(Mini.prepare k).1) ∧
    (Forge.kits k).2 = 3*(Mini.prepare k).2 + 3 := by
  simp only [Forge.kits,Cost.bind,Cost.frame,ret,true_and]
  omega

def Three (k : ℕ) (r : Forge.Kits) :=
  Covers k r.1 ∧ Covers k r.2.1 ∧ Covers k r.2.2

def Length (r : Forge.Kits) := r.1.2.size + r.2.1.2.size + r.2.2.2.size

theorem relations (hn : 0 < n) :
    let k := slots n
    let z := Forge.kits k
    Three k z.1 ∧ Mini.width k + Mini.width k ≤ Time.width n + 2048 ∧
      Length z.1 = 3*Mini.amount k ∧ Mini.amount k < 4*2^2048*n ∧
      z.2 ≤ Amort.miniature*(n*Time.width n)+3 := by
  have p := (Mini.prepare_spec (slots n)).2
  have price : 3*Mini.price (slots n) ≤ Amort.miniature*(n*Time.width n) :=
    Amort.local_price (square hn)
  have cover := covers (slots n)
  dsimp only
  rw [(copies _).1,(copies _).2]
  refine ⟨⟨cover,cover,cover⟩, Amort.digits hn, ?_, local_capacity hn,
    Nat.add_le_add_right ((Nat.mul_le_mul_left _ p).trans price) _⟩
  dsimp only [Length]
  rw [cover.1]
  omega

/-- A valid lookup uses one row address. All 27 returned scalar fields
satisfy their respective arithmetic bounds. -/
theorem inspect {t : Mini.Kit} (h : Covers k t)
    (ha : a < Mini.limit k) (hb : b < Mini.limit k) :
    let z := Mini.inspect (t,a,b)
    Mini.cell t.1.2 a b < t.2.size ∧ Mini.Encoded k a b z.1 ∧ SheetBound k z.1 ∧
      z.2 = 5 := by
  have v := h.2.1.read _ ha _ hb
  simp only [Mini.inspect,h.2.1.base,Mini.lin_eq,Cost.bind]
  rw [h.1]
  exact ⟨Mini.cell_lt ha hb,v,sheet v,rfl⟩

/-- The bounds refer to programs in the scalar instruction set. -/
theorem checked :
    Checked Bit Mini.prepare ∧ Checked Bit Forge.kits ∧ Expr Bit Mini.inspect ∧
    Checked Bit Forge.masks ∧ Checked Bit Dials.plan ∧ Checked Bit VEB.empty ∧
    Checked Bit Radix.prepare :=
  ⟨Mini.prepare_checked,Forge.kits_checked,Mini.inspect_expr,Forge.masks_checked,
    Dials.plan_checked,VEB.empty_checked,Radix.prepare_checked⟩

section Masks

open GMP.Cluster

/-! ## The selector rows for the first decomposition -/

def Rows (D : ℕ) (r : Vectors.Array2) :=
  ∀ i, i < r.size →
    let v := r[i]?.getD (0,0)
    v.1 < D ∧ v.2 < D

theorem selectors {t : Catalog.Table} {r : Vectors.Array2} {K : ℕ}
    (base_eq : t.1 = Geometry.base (stride n)) (ok : Vectors.Accurate t K r) :
    Rows (Mini.limit (slots n)) r := by
  have hi : t.1*4 ≤ slots n := by rw [base_eq,Nat.mul_comm]; exact Dials.base_le n
  have bound : 2^(t.1*4) ≤ Mini.limit (slots n) :=
    Nat.pow_le_pow_right (by decide) (hi.trans
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 32) (slots_lb n))))
  intro i lt
  rw [ok.1] at lt
  rw [ok.2 _ lt]
  exact ⟨(Vectors.build_lt _ _ _).trans_le bound,(Vectors.build_lt _ _ _).trans_le bound⟩

theorem count (n : ℕ) :
    Catalog.count (4*n+1) (stride n) + Vectors.size (4*n+1) (Geometry.base (stride n)) ≤
      chartFee n := by
  unfold chartFee Catalog.price
  apply Nat.add_le_add
  · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _))
      (Nat.le_add_left _ _)
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)) (Nat.le_add_left _ _)

theorem masks (hn : 0 < n) {cols : Probe.Rows} {board : GMP.Cluster.Store}
    (prep : Prepared n cols board (Rake.rounds n)) (m : ℕ) :
    let z := Forge.masks (blueprint n m,board)
    let tab := z.1.2.2.1
    let v := z.1.2.2.2
    Rows (Mini.limit (slots n)) v ∧
    tab.2.size = Catalog.count (4*n+1) (stride n) ∧
    v.size = Vectors.size (4*n+1) (Geometry.base (stride n)) ∧
    tab.2.size + v.size + z.2 ≤ 400000000000000*(n*Time.width n)+2 := by
  obtain ⟨t,r,c,e,acc,u,fee⟩ := Forge.masks_spec prep m
  rw [e]
  have sizes : r.size = Vectors.size (4*n+1) (Geometry.base (stride n)) :=
    u.1.trans (congrArg _ acc.1)
  refine ⟨selectors acc.1 u,acc.2.1,sizes,?_⟩
  change t.2.size + r.size + c ≤ _
  rw [acc.2.1,sizes]
  have p := Amort.chart (square hn)
  have q := count n
  omega

end Masks

/-! ## All powers and backing lengths of a predecessor dictionary -/

theorem ascending (h : i ≤ j) : VEB.radix i ≤ VEB.radix j := by
  rw [VEB.radix_eq,VEB.radix_eq]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem dictionary (h : ℕ) :
    let z := VEB.empty h
    let U := VEB.radix h
    z.1.1.2.2.size = U^2+1 ∧ z.1.2.size = U ∧
    (∀ i ≤ h, z.1.1.2.1[i]? = some (VEB.radix i) ∧ VEB.radix i ≤ U) ∧
    z.2 = 26+9*h := by
  obtain ⟨ok,cost⟩ := VEB.empty_spec h
  refine ⟨?_,ok.data,fun _ hi => ⟨ok.powers _ hi,ascending hi⟩,cost⟩
  obtain ⟨a,e,_⟩ := VEB.powers_eq h
  simp only [VEB.empty,Cost.bind,Cost.frame,e,Cost.mul,Cost.add,Sparse.reserve_size,pow_two]

theorem dictionary_size (n : ℕ) :
    let N := 2*n+1
    let h := VEB.layers N
    let U := VEB.radix h
    N < U ∧ U ≤ (4*N)^4 ∧ (VEB.empty h).1.1.2.2.size ≤ (4*N)^8+1 ∧
      (VEB.empty h).1.2.size ≤ (4*N)^4 := by
  let N := 2*n+1
  let h := VEB.layers N
  have a := VEB.bounded_radix (show 0 < N from Nat.succ_pos _)
  dsimp only
  rw [(dictionary h).1,(dictionary h).2.1]
  refine ⟨VEB.enough (Nat.succ_pos _),a,?_,a⟩
  exact Nat.add_le_add_right ((Nat.pow_le_pow_left a 2).trans_eq (pow_mul (4*N) 4 2).symm) _

theorem daily (hn : 0 < n) :
    (Radix.prepare n).1 ^ 4 ≤ 64*n ∧
    (32*(2*n)^4)^2 < Radix.limit (Radix.prepare n).1 ∧
    Radix.limit (Radix.prepare n).1 ≤ (64*n)^16 := by
  rw [(Radix.prepare_spec n).1]
  refine ⟨Radix.fourth hn,Radix.enough n,?_⟩
  exact (pow_mul (Radix.radix n) 4 16).le.trans (Nat.pow_le_pow_left (Radix.fourth hn) 16)

/-! ## A flag and eleven scalar fields identify a relay -/

theorem street_size (b : ℕ) : Street.capacity b = 2*b^11 := by
  change (b*(b*b))*(2*((((b*(b*(b*b)))*b)*(b*b))*b)) = _
  ring

theorem directory_width (hn : 0 < n) : Dials.width n ≤ 6700*n^3 := by
  have w := Outer.width_le n
  have r : GMP.Cluster.Rake.rounds n+2 ≤ 18*n := by unfold GMP.Cluster.Rake.rounds; omega
  have hi : Parcel.roof (GMP.Cluster.Rake.rounds n) ≤ 324*n^2 := by
    have := Nat.mul_le_mul ((Nat.le_succ _).trans r) r
    exact this.trans_eq (by ring)
  have n2 := Nat.one_le_pow 2 n hn
  have v : (Parcel.roof (GMP.Cluster.Rake.rounds n)+1)*5 ≤ 1625*n^2 := by omega
  have l : 2*n+1+1 ≤ 4*n := by omega
  have prod := Amort.times (a := 4) (l := n) (b := 1625) (r := n^2) l v
  rw [← pow_succ'] at prod
  norm_num only [Nat.reduceAdd] at prod
  change 4*n+1+1+(2+(2*n+1+1)*((Parcel.roof (GMP.Cluster.Rake.rounds n)+1)*5)) ≤ _
  have small : n ≤ n^3 := Nat.le_self_pow (by decide) _
  omega

theorem radius_bound (s : Compact n m) : radius n m ≤ 10000*n^4 := by
  have hn := s.npos
  have low : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have mid : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have := s.capacity.trans (Nat.mul_le_mul_left _ s.finite)
  have a := directory_width hn
  have b := (Amort.slots_le hn).trans (Nat.mul_le_mul_left _ (Outer.width_le n))
  have d := (Amort.order_small hn).trans (Nat.mul_le_mul_left _ (Outer.width_le n))
  unfold radius columns
  omega

theorem relay (s : Compact n m) {p q : Pin}
    (hp : Street.Valid (radius n m) p) (hq : Street.Valid (radius n m) q) :
    let b := radius n m
    Street.address b p < Street.capacity b ∧ Street.capacity b ≤ 2*(10000*n^4)^11 ∧
      (Street.address b p = Street.address b q ↔ p = q) := by
  have h : 0 < radius n m := Nat.zero_lt_of_lt (show Tree.capacity n m < radius n m by
    unfold radius; omega)
  refine ⟨Street.address_lt h hp,?_,Street.distinct h hp hq⟩
  rw [street_size]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (radius_bound s) _)

/-! ## The scalar parameters of the search schedule -/

theorem ceiling (s : Compact n m) :
    Dials.limit n m < (32*(2*n)^4)^2 := by
  have h := s.capacity.trans (Nat.mul_le_mul_left _ s.finite)
  have one := Nat.one_le_pow 4 _ s.npos
  have a : pitch n m + 1 ≤ 32*(2*n)^4 := by
    rw [pitch,mul_pow]; omega
  have b : 0 < pitch n m := Nat.succ_pos _
  exact lt_of_lt_of_le
    (show pitch n m ^ 2 + 1 < (pitch n m+1)^2 by
      rw [pow_two,pow_two,Nat.succ_mul,Nat.mul_succ]; omega)
    (Nat.pow_le_pow_left a _)

theorem jumps (hn : 0 < n) : 2^columns n ≤ 65536*n^2 := by
  have h : 2^order n ≤ 4*n :=
    (Amort.power_upper (Time.width_pos hn)).le.trans
      (Nat.mul_le_mul_left _ (Outer.width_le n))
  rw [columns,pow_add,Nat.mul_comm 2 (order n),pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)).trans_eq (by ring)

theorem layout (s : Compact n m) :
    let z := Dials.plan (n,Tree.capacity n m)
    z.1 = blueprint n m ∧ z.2 ≤ 500000*(m*Time.width n) ∧
    VEB.layers (2*n+1) ≤ 10002*stride n ∧ 2^columns n ≤ 65536*n^2 ∧
    Calendar.rooms (standard n m) ≤ 47*m ∧
    Dials.limit n m < Radix.limit (Radix.prepare n).1 ∧
    Street.capacity (radius n m) ≤ 2*(10000*n^4)^11 := by
  obtain ⟨v,c⟩ := Dials.plan_spec n m
  refine ⟨v,c.trans (Amort.pricing s),Amort.veb_small s.npos,jumps s.npos,
    Amort.rooms s,(ceiling s).trans (daily s.npos).2.1,?_⟩
  rw [street_size]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (radius_bound s) _)

end GMP.Search.Audit
