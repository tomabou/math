import GMP.Panels.Thick.Day

/-!
# Storage bounds for the corrected-coordinate procedures

The address space is a rectangular product of ordinary integer ranges.
Each cell contains one count or one index. These lemmas bound the lengths
of the high-radix array, mixed grid and three lookup maps, together with
the counts in the installed arrays and the shape of the frozen tables.
We use the same radix schedules and arithmetic as the checked routines.
-/

namespace GMP.Audit.Thick

open GMP.Panels GMP.Panels.Thick

open GMP.Cost GMP.Panels.Thick.Measure
variable {n m i j h d r x y : ℕ} {flag : Bool}


/-! ## Numeric magnitudes of both radix schedules -/

theorem binary (n : ℕ) : 2 ^ Time.width n ≤ 4*n+1 := by
  by_cases z : n = 0
  · simp [Time.width,z]
  have step : 1 < 2*n := by omega
  have pos := Nat.clog_pos (show 1 < 2 by decide) step
  have pred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) step
  have e : Time.width n = (Nat.clog 2 (2*n)).pred+1 := Nat.succ_pred_eq_of_pos pos |>.symm
  rw [e,pow_succ]
  omega

theorem linear (n m : ℕ) :
    192 ≤ Navigation.span n m ∧ Navigation.span n m ≤ 384*(n+m+1) ∧
    Navigation.depth n+1 ≤ Navigation.span n m ∧
    2^(Time.width n+1) ≤ Navigation.span n m ∧
    2^(Time.width n+8) ≤ 8*Navigation.span n m := by
  have t : Time.width n ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have p := binary n
  unfold Navigation.span Tree.capacity Navigation.depth
  rw [pow_succ,pow_add]
  norm_num
  omega

theorem power_depth (n m : ℕ) : 2^Navigation.depth n ≤ (Navigation.span n m)^12 := by
  unfold Navigation.depth
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (linear n m).2.2.2.1 _

theorem radius (n m : ℕ) : GMP.Panels.Thick.radix n ≤ Navigation.span n m :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_right (Nat.div_le_self (Time.width n) 8) 1)).trans
      (linear n m).2.2.2.1

theorem power_radix (n m : ℕ) : (GMP.Panels.Thick.radix n)^96 ≤ (8*Navigation.span n m)^12 := by
  change (GMP.Panels.Thick.radix n)^(8*12) ≤ _
  rw [pow_mul]
  apply Nat.pow_le_pow_left _ 12
  unfold GMP.Panels.Thick.radix
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
    (linear n m).2.2.2.2

theorem widths (flag : Bool) (n m : ℕ) :
    let p := Measure.setting flag n m
    Measure.depthD p + 1 ≤ Navigation.span n m ∧
    Measure.slices p ≤ Navigation.span n m ∧
    Measure.level p ≤ Navigation.span n m ∧
    (Measure.level p)^(Measure.slices p) ≤ (8*Navigation.span n m)^12 := by
  obtain ⟨low,_,depth,_⟩ := linear n m
  cases flag
  · exact ⟨depth,(Nat.le_succ _).trans depth,(by exact le_trans (by decide : 2 ≤ 192) low),
      (power_depth n m).trans (Nat.pow_le_pow_left (by omega) _)⟩
  exact ⟨depth,le_trans (by decide : 96 ≤ 192) low,radius n m,power_radix n m⟩

/-! ## Logical lengths of the daily sparse arrays -/

theorem strips (flag : Bool) (n m : ℕ) :
    let p := setting flag n m
    Digits.space (slices p) (level p) (scale p) ≤ (Navigation.span n m)^4 ∧
    Grid.space (depthD p) (scale p) ≤ (Navigation.span n m)^5 := by
  obtain ⟨depth,high,step,_⟩ := widths flag n m
  let N := Navigation.span n m
  have a : scale (setting flag n m) ≤ N := le_rfl
  constructor
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a high) a) step).trans_eq
      (show N*N*N*N = N^4 by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a depth) a)
      depth) a).trans_eq (show N*N*N*N*N = N^5 by ring)

theorem daily (flag : Bool) (n m : ℕ) (L : List Sample) :
    let q := parcel (setting flag n m) L
    q.1.size ≤ (Navigation.span n m)^4 ∧ q.2.size ≤ (Navigation.span n m)^5 := by
  obtain ⟨l,r⟩ := parcel_size (setting flag n m) L
  obtain ⟨u,v⟩ := strips flag n m
  exact ⟨l.trans_le u,r.trans_le v⟩

theorem books (n m : ℕ) (L : Offering.Roll) :
    let N := Navigation.span n m
    let q := Index.index N L
    q.1.size = N ∧ q.2.1.size = N ∧ q.2.2.size = N^3 := by
  simp only [Index.index,Index.positions,batch_size,pow_succ,pow_zero,one_mul,and_self]

theorem turn_range {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) :
    Index.key N a b c < N^3 := by
  simpa only [Index.key,pow_succ,pow_zero,one_mul] using Grid.mix_lt (Grid.mix_lt ha hb) hc

theorem turn_injective {N a b c i j k : ℕ} (hb : b < N) (hc : c < N)
    (hj : j < N) (hk : k < N) :
    Index.key N a b c = Index.key N i j k ↔ a = i ∧ b = j ∧ c = k := by
  rw [Index.key,Index.key,Grid.mix_inj hc hk,Grid.mix_inj hb hj,and_assoc]

/-! ## Frozen ancestor and range-maximum arrays -/

theorem fill_size (g : ℕ → Sparse → ℕ) (n : ℕ) :
    (Maxima.fill g n).size = n := by
  unfold Maxima.fill
  refine Near.Micro.sweep_spec (g := fun i s => Near.Geo.put s i (g i s)) (n := n)
    (s := Near.Geo.blank n) (fun _ (s : Sparse) => s.size = n) rfl ?_
  intro i _ s st
  exact (Near.Geo.put_size _ _ _).trans st

theorem lifts (f : ℕ → ℕ) (n h : ℕ) :
    (Lift.build f n h).size = h*n := by
  unfold Lift.build
  refine Near.Micro.sweep_spec (g := Lift.assign f n) (n := h*n)
    (s := Near.Geo.blank (h*n)) (fun _ (s : Sparse) => s.size = h*n) rfl ?_
  intro i _ s st
  exact (Near.Geo.put_size _ _ _).trans st

theorem lengths (z : Trail.Source) (n m : ℕ) :
    let N := Navigation.span n m
    let H := Navigation.depth n
    let q := Navigation.assemble z n m H N
    q.1.size = H*z.2.2.1.size ∧ q.2.1.1.size = H+1 ∧ q.2.1.2.1.size = N+1 ∧
    q.2.1.2.2.size = (H+1)*N ∧ q.2.2.size = z.2.2.1.size := by
  simp only [Navigation.assemble,Lift.plan,lifts,Navigation.ranges,Maxima.prepare,
    Maxima.blocks,Maxima.logs,Maxima.powers,fill_size,Navigation.calendar,batch_size,and_self]

theorem atlas {n m k : ℕ} {G : GMP.Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : UMP.HI.State (GMP.Search.Ordered.Input.Node n m) Graphic.Bit}
    {a : GMP.Search.Frozen.Archive} {f : FrozenChart G s t k a}
    {L : Trail.Library} {P : Tour.Points} {W : Type}
    (base : Base f L P) (w : W) :
    let N := Navigation.span n m
    let q := ((Navigation.startAtlas W).run (f.stems L a.rows P w,k)).1.2.2
    q.1.size ≤ N^2 ∧ q.2.1.1.size ≤ N ∧ q.2.1.2.1.size ≤ N+1 ∧
      q.2.1.2.2.size ≤ N^2 ∧ q.2.2.size ≤ N := by
  dsimp only
  rw [Navigation.atlas_value base w]
  obtain ⟨a,b,c,d,e⟩ := lengths (Trail.source f) n m
  have high := (linear n m).2.2.1
  have small : (Trail.source f).2.2.1.size ≤ Navigation.span n m := by
    change f.charts.1.size ≤ _
    rw [f.table_size]
    unfold Navigation.span
    omega
  exact ⟨a.trans_le ((Nat.mul_le_mul ((Nat.le_succ _).trans high) small).trans_eq
    (pow_two _).symm), b.trans_le high,c.le,d.trans_le
      ((Nat.mul_le_mul high le_rfl).trans_eq (pow_two _).symm), e.trans_le small⟩

/-! ## Keys, payloads and repeated probes -/

variable {k : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (GMP.Search.Ordered.Input.Node n m) Graphic.Bit}
  {a : GMP.Search.Frozen.Archive} {f : FrozenChart G s t k a}
  {B : f.Bag} {A : Offering.Roll} {v : Offering.Entry}

theorem keys (ok : Census.Printed B A.toList) (hv : v ∈ A.toList) :
    let N := Navigation.span n m
    v.1 < N ∧ Index.owner v < N ∧ Index.slot N v < N^3 := by
  have low : 0 < Navigation.span n m := lt_of_lt_of_le (by decide : 0 < 192) (linear n m).1
  obtain ⟨valid,x,_,eq⟩ := ok.legal _ hv
  have owner : Index.owner v < Navigation.span n m := by
    rcases valid with blank|⟨J,_,info⟩
    · exact (congrArg Index.owner blank).trans_lt low
    exact info.label.trans_lt (Index.id_lt J)
  refine ⟨eq.trans_lt (Index.name_lt x),owner,?_⟩
  unfold Index.slot
  split
  next b => exact turn_range owner (Index.coded_lt ok hv) b
  exact pow_pos low _

theorem rows (ok : Census.Printed B A.toList) :
    A.size ≤ Navigation.span n m := by
  have sub : (A.toList.map Prod.fst).toFinset ⊆ Finset.range (Navigation.span n m) := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_range.mpr (keys ok hw).1
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup ok.fresh,List.length_map,Array.length_toList,
    Finset.card_range] at bound
  exact bound

theorem payload (ok : Census.Printed B A.toList) (κ : Offering.Entry → ℕ)
    (h : i < d) :
    (Index.positions κ d A).value i ≤ Navigation.span n m := by
  rcases batch_mem (row := fun j => (κ (Index.rowAt A j),j+1)) (l := A.size) h
      (fun y => y ≤ Navigation.span n m)
      (fun _ lt _ => Nat.le_trans lt (rows ok)) with hit|zero
  · exact hit
  exact zero.1.trans_le (Nat.zero_le _)

theorem high_address (flag : Bool) (n m : ℕ) :
    let p := setting flag n m
    ∀ {v w : Digits.Cell}, Digits.Fits (slices p) (level p) (scale p) v →
      Digits.Fits (slices p) (level p) (scale p) w →
      let key := Digits.index (slices p) (level p) (scale p)
      key v < (Navigation.span n m)^4 ∧ (key v = key w ↔ v = w) := by
  intro p v w vl wl
  exact ⟨vl.lt.trans_le (strips flag n m).1,vl.inj wl⟩

theorem mixed_address (flag : Bool) (n m : ℕ) :
    let p := setting flag n m
    ∀ {v w : Grid.Box}, Grid.Fits (depthD p) (scale p) v →
      Grid.Fits (depthD p) (scale p) w →
      let key := Grid.address (depthD p) (scale p)
      key v < (Navigation.span n m)^5 ∧ (key v = key w ↔ v = w) := by
  intro p v w vl wl
  exact ⟨vl.lt.trans_le (strips flag n m).2,vl.inj wl⟩

/-! ## Bounds for the accumulated scalar counts -/

def Small (s : Sparse) (c : ℕ) := ∀ i, s.value i ≤ c
def Growth (g : Sparse → Sparse) (b : ℕ) :=
  ∀ {s : Sparse} {c : ℕ}, Small s c → Small (g s) (c+b)

theorem count_step {s : Sparse} {c i v : ℕ} (init : Small s c) (nv : v ≤ c+1) :
    Small (Near.Geo.put s i v) (c+1) := by
  intro j
  by_cases fit : i < s.size
  · unfold Near.Geo.put
    rw [Sparse.value_setAt fit]
    split
    · exact nv
    exact (init j).trans (Nat.le_succ _)
  simpa only [Near.Geo.put,Sparse.setAt,branch,Cost.lt,fit,decide_false,ret,ite_false,
    Bool.false_eq_true] using (init j).trans (Nat.le_succ c)

theorem count_loop (g : ℕ → Sparse → Sparse) {b : ℕ}
    (cost : ∀ i, Growth (g i) b) (n : ℕ) :
    Growth (fun s => Near.Micro.sweep g s n) (n*b) := by
  intro s c init
  induction n with
  | zero => simpa only [Near.Micro.sweep,zero_mul,Nat.add_zero] using init
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact cost n ih

theorem digit_gain (d r n k x v : ℕ) (unit : v ≤ 1) :
    Growth (Digits.insert false d r n k x v) (r*d) := by
  unfold Digits.insert Digits.push
  apply count_loop
  intro j
  unfold Digits.stripe
  suffices g : ∀ t, Growth (fun s =>
      Digits.amend false (if x/r^t%r < j then v else 0) s
        (Digits.index d r n (Digits.slot r k x t j))) 1 by
    intro s c hs
    simpa only [Nat.mul_one] using count_loop _ g d hs
  intro t s c hs
  apply count_step hs
  unfold Digits.join
  rw [ite_eq_right (by decide : ¬false=true)]
  exact Nat.add_le_add (hs _) (by split <;> omega)

theorem grid_gain (h n k x y : ℕ) :
    Growth (Grid.insert h n k x y) ((h+1)*(h+1)) := by
  unfold Grid.insert Grid.push
  apply count_loop
  intro i
  unfold Grid.stripe
  suffices g : ∀ j, Growth (fun s =>
      Grid.bump s (Grid.address h n (Grid.point k x y i j))) 1 by
    intro s c hs
    simpa only [Nat.mul_one] using count_loop _ g (h+1) hs
  intro j s c hs
  exact count_step hs (Nat.add_le_add_right (hs _) _)

theorem charge_gain (p : Dial) (u : Sample) (j : Bool) :
    Growth (Measure.charge p u j) (level p * slices p) := by
  unfold Measure.charge
  apply digit_gain
  unfold weight
  split <;> decide

theorem turn_gain (p : Dial) (u : Sample) (i j : Bool) :
    Growth (Measure.trace p u i j) ((depthD p+1)*(depthD p+1)) :=
  grid_gain _ _ _ _ _

theorem accumulated (p : Dial) (L : List Sample) :
    let q := parcel p L
    Small q.1 (L.length * (level p * slices p) * 2) ∧
    Small q.2 (L.length * ((depthD p+1)*(depthD p+1)) * 4) := by
  induction L using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | append_singleton L u ih =>
    have eq : parcel p (L ++ [u]) = feed p (parcel p L) u := by simp [parcel]
    have a := charge_gain p u true (charge_gain p u false ih.1)
    have b := turn_gain p u true true (turn_gain p u true false
      (turn_gain p u false true (turn_gain p u false false ih.2)))
    dsimp only
    rw [eq,List.length_append,List.length_singleton,Nat.succ_mul,Nat.succ_mul]
    exact ⟨fun i => (a i).trans (by omega),fun i => (b i).trans (by omega)⟩

variable {V : Edition} {σ : ℕ → ℕ}

theorem installed (auth : Authorized flag B σ V) :
    let N := Navigation.span n m
    V.2.1.1.size ≤ N ∧
    V.2.2.1.size ≤ N^4 ∧ V.2.2.2.size ≤ N^5 ∧
    Small V.2.2.1 (N^3*2) ∧ Small V.2.2.2 (N^3*4) := by
  let N := Navigation.span n m
  let L := V.2.1.1.toList.map (witness n a.rows σ)
  have bound := rows auth.ready.printed
  have len : L.length ≤ N := by simpa only [L,List.length_map,Array.length_toList] using bound
  have pick : V.2.2 = parcel (setting flag n m) L := by
    rw [auth.ready.scanned,auth.configured]
    rfl
  dsimp only
  rw [pick]
  obtain ⟨a,b⟩ := daily flag n m L
  obtain ⟨u,v⟩ := accumulated (setting flag n m) L
  obtain ⟨d,q,c,_⟩ := widths flag n m
  have first := Nat.mul_le_mul len (Nat.mul_le_mul c q)
  have last := Nat.mul_le_mul len (Nat.mul_le_mul d d)
  rw [show N * (N*N) = N^3 by ring] at first last
  exact ⟨bound,a,b,fun i => (u i).trans (Nat.mul_le_mul_right _ first),
    fun i => (v i).trans (Nat.mul_le_mul_right _ last)⟩

end GMP.Audit.Thick
