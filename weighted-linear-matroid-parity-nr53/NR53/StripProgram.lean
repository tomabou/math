import NR53.ForceArea
import NR53.RatioUnit
import NR53.ForceCompact

/-! Consecutive row blocks retain their original indices. A final empty block also handles the case of an empty heavy side. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Force.Heavy
open Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force.Panel
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i : ℕ}

section

def partsNo (x : Heavy F) := x.a/x.spread+1
def takeNo (x : Heavy F) (k : ℕ) := min x.spread (x.a-k*x.spread)
def band (x : Heavy F) (k : ℕ) : Ids := (x.takeNo k,tab 0 (x.takeNo k) (fun j => k*x.spread+j))

theorem band_in (v : i < x.takeNo k) : (x.band k).2 i = k*x.spread+i := tab_in _ _ v

theorem band_records (x : Heavy F) (k : ℕ) : Records x.a (x.band k) := by
  constructor
  · intro i h
    rw [band_in h]
    change i < x.takeNo k at h
    unfold takeNo at h
    omega
  · intro i h j h' u
    rw [band_in h,band_in h'] at u
    exact Nat.add_left_cancel u

theorem place_row (h : i < x.a) :
    ∃ k < x.partsNo, ∃ j < (x.band k).1, (x.band k).2 j = i := by
  have p : 0 < x.spread := Nat.succ_pos _
  have d : i/x.spread*x.spread + i%x.spread = i := by
    rw [mul_comm,add_comm];exact Nat.mod_add_div _ _
  have b : i%x.spread < x.takeNo (i/x.spread) :=
    lt_min (Nat.mod_lt _ p) (by omega)
  exact ⟨_,Nat.lt_succ_of_le (Nat.div_le_div_right h.le),_,b,(band_in b).trans d⟩

variable [DecidableEq F]

def part (x : Heavy F) (k : ℕ) : Ids × Ids := (x.band k,x.selected.2)

theorem bounded (x : Heavy F) (k : ℕ) : Ranges x (x.part k) :=
  ⟨band_records _ _,x.ranges.right⟩

theorem retained (i : Fin x.a) :
    ∃ k < x.partsNo, x.lft i ∈ Set.range (x.bounded k).embed := by
  obtain ⟨k,u,j,v,e⟩ := place_row (x:=x) i.isLt
  exact ⟨k,u,_,Fin.ext (((x.bounded k).leftAt j v).trans (congrArg (x.q+·) e))⟩

end

/-! A common strip budget that counts the light prefix at every block, even if no block succeeds. -/
def extent (x : Heavy F) := x.c+min x.spread x.a+1
def work (x : Heavy F) := x.extent*x.spread*logFactor (64*x.spread)
def space (x : Heavy F) := (x.a+x.c+1)*x.spread+(x.b+1)*(x.c+1)
def volume (x : Heavy F) := x.space*logFactor (64*x.spread)

theorem take_bound (x : Heavy F) (k : ℕ) : x.takeNo k ≤ min x.spread x.a := by
  unfold takeNo; omega

theorem work_pos (x : Heavy F) : 0 < x.work :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (logFactor_pos _)

theorem volume_pos (x : Heavy F) : 0 < x.volume :=
  Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _)
    (logFactor_pos _)

theorem space_eq (x : Heavy F) : x.space = x.area + x.a*x.c := by
  unfold space spread area
  ring

theorem total_work (x : Heavy F) : x.partsNo * x.work ≤ 3*x.volume := by
  have h : x.extent ≤ 2*x.spread := by unfold extent spread; omega
  have e : x.extent ≤ x.a+x.c+1 := by unfold extent;omega
  have a : x.partsNo*x.extent ≤ 3*(x.a+x.c+1) := by
    unfold partsNo
    rw [Nat.succ_mul]
    have z := Nat.mul_le_mul_left (x.a/x.spread) h
    have y := Nat.div_mul_le_self x.a x.spread
    nlinarith
  calc
    _ = (x.partsNo*x.extent)*x.spread*logFactor (64*x.spread) := by unfold work;ring
    _ ≤ 3*(x.a+x.c+1)*x.spread*logFactor (64*x.spread) := by gcongr
    _ ≤ _ := by
      unfold volume space
      rw [mul_assoc 3,mul_assoc 3]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

/-! Compute the column basis once. Its dimensions are the light row count and the heavy column count. -/
section
variable [DecidableEq F] {J : Type*} {δ : ℝ}

def bill (δ : ℝ) (x : Heavy F) :=
  (x.volume:ℝ) + WideChoice.tariff (9/4+δ) x.c x.b

theorem volume_le (δ : ℝ) (x : Heavy F) : (x.volume:ℝ) ≤ bill δ x :=
  le_add_of_nonneg_right (WideChoice.nonneg ..)

theorem cost_pos (δ : ℝ) (x : Heavy F) : 1 ≤ bill δ x :=
  (Nat.one_le_cast.mpr x.volume_pos).trans (volume_le ..)

theorem cols_fit (δ : ℝ) (x : Heavy F) :
    (x.c:ℝ) ≤ bill δ x ∧ (x.b:ℝ) ≤ bill δ x ∧ (x.c:ℝ)*x.b ≤ bill δ x := by
  have s : (x.b+1)*(x.c+1) ≤ x.volume :=
    (Nat.le_add_left _ ((x.a+x.c+1)*x.spread)).trans
      (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  have f (i : ℕ) (a : i ≤ x.volume) : (i:ℝ) ≤ bill δ x :=
    (Nat.cast_le.mpr a).trans (volume_le ..)
  rw [← Nat.cast_mul]
  exact ⟨f _ (by nlinarith),f _ (by nlinarith),f _ (by nlinarith)⟩

theorem paid_columns (h : 0 < δ) (x : J → Heavy F) (v : ∀ i, Size (x i)) :
    Paid F x (fun i => (x i).selected.2) (fun i => bill δ (x i)) := by
  have u : Budget (fun i => bill δ (x i)) := fun i => cost_pos ..
  have z := Fixed.var (F:=F) (X:=Heavy F)
  have w := Fixed.var (F:=F) (X:=(Heavy F × ℕ) × ℕ)
  have g := w.fst.fst
  have m := g.snd.snd.snd.fst
  have r := z.snd.fst.fst.payRect z.fst.snd
    ((m.get w.fst.snd).get (g.snd.fst.snd.inc w.snd)) x u (fun i => cols_fit ..)
  have q := ((z.snd.fst.fst.pair z.fst.snd).paid x u).pair r
  exact q.seq (paid_basis (square_product F δ h) (by linarith)
    (c ∘ x) (b ∘ x) (cols ∘ x) (fun i => (v i).pos) u
    (fun i => (cols_fit δ (x i)).2.1) (fun _ _ => le_add_of_nonneg_left (by positivity)))

end

/-! Estimate the real panel and the two-terminal ordinary instance before making the test. -/
section
variable [DecidableEq F]

def slab (x : Heavy F) (k : ℕ) := x.tiny (x.part k)
theorem Size.slab_dimensions (w : Size x) (k : ℕ) :
    (x.slab k).r+4 ≤ 4*x.extent ∧ (x.slab k).t+4 ≤ 4*x.spread ∧
    (x.slab k).loom.r+1 ≤ 5*x.extent ∧ (x.slab k).loom.r+1 ≤ 7*x.spread ∧
    (x.slab k).loom.p ≤ 6*x.spread := by
  have p := take_bound x k
  have c : x.selected.2.1 ≤ x.c := few x.c x.b x.cols
  have b : (x.slab k).loom.b ≤ x.c+x.takeNo k := w.tokens (x.part k)
  have f := w.purePairs
  have g := w.groups
  have l := w.shared
  change x.c+x.takeNo k+4 ≤ 4*x.extent ∧
    x.d+x.selected.2.1+4 ≤ 4*x.spread ∧
    2*((x.slab k).loom.b+x.h)+2+1 ≤ 5*x.extent ∧
    2*((x.slab k).loom.b+x.h)+2+1 ≤ 7*x.spread ∧
    (x.slab k).loom.b+(x.h+(x.q+x.takeNo k+x.selected.2.1+(x.p+2))) ≤ 6*x.spread
  unfold extent
  unfold spread at p ⊢
  omega

theorem Size.slab_fee (w : Size x) (k : ℕ) :
    (x.slab k).fee ≤ (111*x.work:ℕ) := by
  obtain ⟨r,t,u,b,v⟩ := w.slab_dimensions k
  let a := (x.slab k).loom.baseInput
  change a.rows+1 ≤ 5*x.extent at u
  change a.rows+1 ≤ 7*x.spread at b
  change a.pairs ≤ 6*x.spread at v
  have s : spanSize a+1 ≤ 19*x.spread := by unfold spanSize; omega
  have m : HI.levels a ≤ logFactor (64*x.spread) := by
    apply logFactor_mono
    unfold HI.span HI.room
    omega
  have q : ((x.slab k).r+4)*((x.slab k).t+4)+HI.prepTime a ≤ 111*x.work := by
    calc
      _ ≤ (4*x.extent)*(4*x.spread)+(5*x.extent)*(19*x.spread)*logFactor (64*x.spread) :=
        Nat.add_le_add (Nat.mul_le_mul r t) (Nat.mul_le_mul (Nat.mul_le_mul u s) m)
      _ ≤ _ := by
        unfold work
        nlinarith [Nat.le_mul_of_pos_right (x.extent*x.spread) (logFactor_pos (64*x.spread))]
  unfold Panel.fee HI.runTime
  exact_mod_cast q

end

/-! Compute the index list of a row block using scalar operations and a fresh tabulation. -/
section
variable [DecidableEq F] {J : Type*} {T : J → ℝ}

theorem fixed_spread : Fixed F fun z : Heavy F => z.spread :=
  (Fixed.var.snd.fst.fst.inc Fixed.var.snd.fst.snd).inc (.num 1)

theorem fixed_parts : Fixed F fun z : Heavy F => z.partsNo :=
  (Fixed.var.fst.fst.quot fixed_spread).inc (.num 1)

theorem fixed_start : Fixed F fun z : Heavy F × ℕ => z.2*z.1.spread :=
  Fixed.var.snd.times (Fixed.var.fst.seq fixed_spread)

theorem fixed_take : Fixed F fun z : Heavy F × ℕ => z.1.takeNo z.2 := by
  have z := Fixed.var (F:=F) (X:=Heavy F × ℕ)
  have s := z.fst.seq fixed_spread
  have d := z.fst.fst.fst.dec (fixed_start (F:=F))
  apply (s.dec (s.dec d)).congr
  intro x
  unfold takeNo a
  omega

theorem paid_band (x : J → Heavy F) (j : J → ℕ) (b : Budget T)
    (l : ∀ i, ((x i).takeNo (j i):ℝ) ≤ T i) :
    Paid F (fun i => (x i,j i)) (fun i => (x i).band (j i)) T := by
  let z := fun i => (x i,j i)
  have v := Fixed.var (F:=F) (X:=(Heavy F × ℕ) × ℕ)
  exact (fixed_take.paid z b).pair (fixed_take.payTab (Fixed.num 0)
    ((v.fst.seq fixed_start).inc v.snd) z b l)

theorem row_budget (x : Heavy F) (k : ℕ) :
    (x.takeNo k:ℝ) ≤ ((111*x.work:ℕ):ℝ) := by
  have q : x.takeNo k ≤ x.extent := by unfold extent;have := x.take_bound k;omega
  have r : x.extent ≤ x.work :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _ : 0 < x.spread)).trans
      (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  exact Nat.cast_le.mpr (q.trans (r.trans (by omega)))

end

/-! A witness uses at most one of the row candidates in the common class. Only the columns require elimination. -/
section
variable [DecidableEq F]

def visible (x : Heavy F) : Set (Fin x.count) :=
  {j | (∃ i, j = x.lft i) ∨ ∀ k, j ∈ Set.range (x.bounded k).embed}

theorem Fringe.reduced [Fintype I] [DecidableEq I] (g : Fringe x D f row num B) (a : Alt B) :
    Sufficient B D x.visible := by
  intro j
  rcases parts j with u|⟨i,rfl⟩|⟨i,rfl⟩
  · apply Submodule.subset_span
    exact ⟨j,⟨Or.inr (fun k => ⟨_,Fin.ext ((x.bounded k).light j.val u)⟩),rfl⟩,rfl⟩
  · apply Submodule.subset_span
    exact ⟨_,⟨Or.inl ⟨i,rfl⟩,rfl⟩,rfl⟩
  · apply g.right_gen a i
    rintro k ⟨v,h,e⟩
    apply Submodule.subset_span
    exact ⟨x.rgt k,⟨Or.inr (fun s =>
      ⟨_,Fin.ext (((x.bounded s).rightAt v h).trans (congrArg (x.q+x.a+·) e))⟩),
        g.rtag k i⟩,rfl⟩

theorem Fringe.locate (g : Fringe x D f row num B) {C : Set (Fin x.count)}
    (u : C ⊆ x.visible) (b : Arraying.allowed D C) :
    ∃ k < x.partsNo, C ⊆ Set.range (x.bounded k).embed := by
  by_cases h : ∃ i, x.lft i ∈ C
  · obtain ⟨i,v⟩ := h
    obtain ⟨k,w,t⟩ := retained (x:=x) i
    refine ⟨k,w,fun j m => ?_⟩
    rcases u m with ⟨l,rfl⟩|p
    · rw [b.1 m v (g.ltag l i)]
      exact t
    · exact p k
  · refine ⟨0,Nat.succ_pos _,fun j m => ?_⟩
    rcases u m with ⟨l,rfl⟩|p
    · exact (h ⟨l,m⟩).elim
    · exact p 0

end

/-! The subpanel test either lifts to the original fan or certifies that this block cannot provide a witness. -/
section

def query (x : Heavy F) (y : Ids × Ids) [DecidableEq F] :=
  x.output y (x.tiny y).answer

variable [DecidableEq F] [Fintype I] [DecidableEq I]

theorem Fringe.query_ok (l : Fringe x D f row num B) (h : Alt B) (s : Ranges x y) :
    ((x.query y).1 = true ↔ ∃ L C, C ⊆ Set.range s.embed ∧ Valid B D f L C) ∧
    ((x.query y).1 = true →
      Valid B D f (mask x.p (x.query y).2.1) (mask x.count (x.query y).2.2)) := by
  obtain ⟨w,m,r,g⟩ := l.layout s
  obtain ⟨u,v⟩ := Panel.correct _ _ _ _ _ _ g (h.pull w)
  have a : (x.query y).1 = true ↔
      ∃ L C, Valid (B.submatrix w w) (subfan D s.embed) f L C := u
  refine ⟨a.trans ?_,fun b => ?_⟩
  · constructor
    · rintro ⟨L,Z,b⟩
      exact ⟨L,s.embed '' Z,Set.image_subset_range _ _,(sub_valid r Z).mp b⟩
    · rintro ⟨L,C,q,b⟩
      refine ⟨L,s.embed ⁻¹' C,(sub_valid r _).mpr ?_⟩
      rw [Set.image_preimage_eq_of_subset q]
      exact b
  · have e : mask x.count (x.query y).2.2 =
        s.embed '' mask (x.nr y) (x.tiny y).answer.2.2 :=
      Force.image (e:=x.toOld y) (fun _ => rfl) _
    rw [e]
    exact (sub_valid r _).mp (v b)

theorem Fringe.complete (l : Fringe x D f row num B) (h : Alt B) :
    (∃ k < x.partsNo, (x.query (x.part k)).1 = true) ↔ ∃ L C, Valid B D f L C := by
  constructor
  · rintro ⟨k,_,v⟩
    obtain ⟨L,C,_,s⟩ := (l.query_ok h (x.bounded k)).1.mp v
    exact ⟨L,C,s⟩
  · intro m
    obtain ⟨L,C,r,s⟩ := ((l.reduced h).exists_iff h l.separate).mp m
    obtain ⟨k,q,t⟩ := l.locate r s.1
    exact ⟨k,q,(l.query_ok h (x.bounded k)).1.mpr ⟨L,C,t,s⟩⟩

end

/-! Deterministic scan of all row blocks. The returned flags always belong to one successful two-gate query. -/
section

def prefer (v w : Reply) : Reply := if v.1 then v else w
def noneFound : Reply := (false,fun _ => false,fun _ => false)
def inspect (v : ℕ → Reply) := scan noneFound (fun j r => prefer (v j) r)

theorem inspect_ok (v : ℕ → Reply) (n : ℕ) :
    ((inspect v n).1 = true ↔ ∃ i < n, (v i).1 = true) ∧
    ((inspect v n).1 = true → ∃ i < n, inspect v n = v i) := by
  induction n with
  | zero => simp [inspect,scan,noneFound]
  | succ n ih =>
    have e : inspect v (n+1) = prefer (v n) (inspect v n) := rfl
    rw [e,prefer]
    by_cases h : (v n).1 = true
    · rw [ite_eq_left h]
      exact ⟨⟨fun t => ⟨n,Nat.lt_succ_self _,t⟩,fun _ => h⟩,
        fun _ => ⟨_,Nat.lt_succ_self n,rfl⟩⟩
    rw [ite_eq_right h]
    refine ⟨ih.1.trans ⟨?_,?_⟩,fun t => ?_⟩
    · rintro ⟨i,l,b⟩; exact ⟨i,Nat.lt_succ_of_lt l,b⟩
    · rintro ⟨i,l,b⟩
      have : i ≠ n := by intro w; subst i; contradiction
      exact ⟨i,by omega,b⟩
    · obtain ⟨i,l,u⟩ := ih.2 t
      exact ⟨i,Nat.lt_succ_of_lt l,u⟩

variable [DecidableEq F]
def process (x : Heavy F) (j : ℕ) := x.query (x.part j)
def run (x : Heavy F) := inspect x.process x.partsNo

theorem good (x : Heavy F) : Good x x.run := by
  intro I _ _ D f row num B l h
  have a := inspect_ok x.process x.partsNo
  refine ⟨a.1.trans (l.complete h),fun b => ?_⟩
  obtain ⟨i,_,g⟩ := a.2 b
  change x.run = x.query (x.part i) at g
  rw [g] at b ⊢
  exact (l.query_ok h (x.bounded i)).2 b

end

/-! A charged test given the already selected column indices. -/
section
variable [DecidableEq F] {J : Type*}

def pairFile (x : Heavy F) := (x,x.selected.2)
def payPart (x : Heavy F) := ((111*x.work:ℕ):ℝ)

theorem part_pos (x : Heavy F) : 1 ≤ x.payPart :=
  Nat.one_le_cast.mpr (Nat.mul_pos (by decide) x.work_pos)

theorem paid_query (z : J → Plan F) :
    Paid F z (fun i => (z i).1.query (z i).2)
      (fun i => fee ((z i).1.tiny (z i).2)) := by
  let p := fun i => (z i).1.tiny (z i).2
  have g : Paid F z (fun i => (p i).answer) (fun i => (p i).fee) :=
    (paid_panel z).seq (Panel.paid_answer F p)
  exact (Paid.input.pair g).seq (paid_output z (fun i => (p i).answer))

theorem paid_process (x : J → Heavy F) (v : ∀ i, Size (x i)) (k : J → ℕ) :
    Paid F (fun i => ((x i).pairFile,k i)) (fun i => (x i).process (k i))
      (fun i => (x i).payPart) := by
  let z := fun i => ((x i).pairFile,k i)
  have q : Budget (fun i => (x i).payPart) := fun _ => part_pos _
  have b := Paid.input (F:=F) (a:=z) (T:=fun i => (x i).payPart)
  have r := (b.fst.fst.pair b.snd).seq
    (paid_band x k q (fun i => row_budget (x i) (k i)))
  exact (b.fst.fst.pair (r.pair b.fst.snd)).seq
    ((paid_query (fun i => (x i,(x i).part (k i)))).mono (fun i => (v i).slab_fee _))

end

/-! The same program constructs the one column basis, scans the row blocks, and recovers a successful mask. -/
section
variable [DecidableEq F] {J : Type*} {δ : ℝ}

theorem pay_total (δ : ℝ) (x : Heavy F) :
    (x.partsNo:ℝ)*x.payPart ≤ (↑(333:ℕ):ℝ)*bill δ x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (volume_le δ x) (by positivity))
  unfold payPart
  exact_mod_cast (show x.partsNo*(111*x.work) ≤ 333*x.volume by nlinarith [total_work x])

theorem paid_loop (δ : ℝ) (x : J → Heavy F) (v : ∀ i, Size (x i)) :
    Paid F (fun i => (x i).pairFile) (fun i => (x i).run) (fun i => bill δ (x i)) := by
  let n := fun i => (x i).partsNo
  let u := fun i => (x i).payPart
  let t := fun i => bill δ (x i)
  let z := fun i => (x i).pairFile
  let r := fun i => inspect (x i).process
  have a : Budget t := fun _ => cost_pos ..
  have b : Budget u := fun _ => part_pos _
  have y := Fixed.var (F:=F) (X:=Heavy F × Ids)
  have l := (y.fst.seq fixed_parts).paid z a
  have p : Paid F z (fun i => r i 0) t :=
    ((Fixed.bit false).pair ((Fixed.bit false).empty.pair (Fixed.bit false).empty)).paid _ a
  refine Paid.loop (s:=r) (n:=n) a b 333 (fun i => pay_total ..) l p ?_
  let q := fun i : Tick n => ((z i.1,i.2.val),r i.1 i.2.val)
  have w := Paid.input (F:=F) (a:=q) (T:=fun i => u i.1)
  have j := w.fst.seq (paid_process (fun i : Tick n => x i.1)
    (fun i => v i.1) (fun i => i.2.val))
  have g := Fixed.var (F:=F) (X:=Reply × Reply)
  exact (j.pair w.snd).thenFixed (g.fst.fst.branch g.fst g.snd) (fun _ => part_pos _)

theorem paid (h : 0 < δ) (x : J → Heavy F) (v : ∀ i, Size (x i)) :
    Paid F x (fun i => (x i).run) (fun i => bill δ (x i)) :=
  (Paid.input.pair (paid_columns h x v)).seq (paid_loop δ x v)

end

end NR53.Force.Heavy
