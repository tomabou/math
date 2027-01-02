import NR53.WallBank
import NR53.SimplifyCost
import NR53.WallBankSpec
import NR53.ConcatCost

/-! All filtering uses scalar forward scans. The inverse is filled
only over the enumerated positions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section
variable {v₀ : X → Bank F} {a₀ i₀ j₀ : X → ℕ}
  {v₁ : ι → Bank F} {a₁ j₁ : ι → ℕ}

theorem fixed_approved (h : Fixed F v₀) (u : Fixed F a₀)
    (j : Fixed F j₀) (i : Fixed F i₀) :
    Fixed F (fun x => approved (v₀ x) (a₀ x) (j₀ x) (i₀ x)) :=
  (h.fst.snd.get i).both (fixed_includeAt u j (h.snd.get i))

theorem fixed_paired (h : Fixed F v₀) (u : Fixed F a₀)
    (j : Fixed F j₀) (i : Fixed F i₀) :
    Fixed F (fun x => paired (v₀ x) (a₀ x) (j₀ x) (i₀ x)) :=
  (fixed_approved h u (j.inc (.num 1)) (i.quot (.num 2))).both
    ((j.eq u).either ((i.rem (.num 2)).eq (.num 0)))

theorem paid_upper (v : ι → Bank F) (a j : ι → ℕ)
    (h : Budget U) (sz : ∀ i, ((2*(v i).1.1:ℕ):ℝ) ≤ U i) :
    Paid F (fun i => (v i,a i,j i)) (fun i => upperIds (v i) (a i) (j i)) U := by
  have x := Fixed.var (F := F) (X := Bank F × ℕ × ℕ)
  have y := Fixed.var (F := F) (X := (Bank F × ℕ × ℕ) × ℕ)
  exact Fixed.enumerate ((Fixed.num 2).times x.fst.fst.fst)
    (fixed_paired y.fst.fst y.fst.snd.fst y.fst.snd.snd y.snd) _ h sz

theorem paid_mid (v : ι → Bank F) (a : ι → ℕ)
    (h : Budget U) (sz : ∀ i, ((v i).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (v i,a i)) (fun i => midIds (v i) (a i)) U := by
  have x := Fixed.var (F := F) (X := Bank F × ℕ)
  have y := Fixed.var (F := F) (X := (Bank F × ℕ) × ℕ)
  exact Fixed.enumerate x.fst.fst.fst
    (fixed_approved y.fst.fst y.fst.snd (y.fst.snd.inc (.num 1)) y.snd) _ h sz

theorem paid_inverse (d : ι → Ids) (h : Budget U) (sz : ∀ i, ((d i).1:ℝ) ≤ U i) :
    Paid F d (fun i => inverse (d i)) U := by
  have y := Fixed.var (F := F) (X := Ids × ℕ)
  exact Refine.paid_last Fixed.left (y.fst.snd.get y.snd) d h sz

theorem paid_roots (s : ι → Source) (h : Budget U) (sz : ∀ i, ((s i).1:ℝ) ≤ U i) :
    Paid F s (fun i => roots (s i)) U := by
  have y := Fixed.var (F := F) (X := Source × ℕ)
  exact Fixed.enumerate Fixed.left (y.fst.snd.get y.snd) s h sz

end

/-! Generating the central pair addresses, unit strip and upper
strips. No vector is copied when reading a support handle. -/
theorem paid_targets (v : ι → Bank F) (a : ι → ℕ)
    (h : Budget U) (sz : ∀ i, ((2*(v i).1.1:ℕ):ℝ) ≤ U i) :
    Paid F (fun i => (v i,a i)) (fun i => targets (v i) (a i)) U := by
  have z (i) : ((v i).1.1:ℝ) ≤ U i := (Nat.cast_le.mpr (by omega)).trans (sz i)
  have m := paid_mid v a h z
  have x := Paid.input (F := F) (a := fun i => (v i,a i)) (T := U)
  have y := (x.fst.pair (x.snd.pair x.snd)).seq (paid_upper v a a h sz)
  have r := y.seq (paid_inverse _ h (fun i => (Nat.cast_le.mpr
    (Forest.sub_bound _ _)).trans (sz i)))
  have p := Fixed.var (F := F) (X := (Ids × Mem ℕ) × ℕ)
  have b := (Fixed.num 2).times (p.fst.fst.snd.get p.snd)
  have f := (p.fst.snd.get b).pair (p.fst.snd.get (b.inc (.num 1)))
  exact m.fst.pair ((m.pair r).seq (Fixed.payTab (Fixed.left.fst)
    ((Fixed.num 0).pair (.num 0)) f _ h (fun i => (Nat.cast_le.mpr
      (Forest.sub_bound _ _)).trans (z i))))

theorem fixed_nilEnd : Fixed F (fun _ : X => nilEnd F) :=
  ((Fixed.bit false).pair fixed_zeroTag).pair
    (fixed_basePoint ((Fixed.bit false).pair (.num 0)) (.lit 0))

theorem fixed_makeEnds {g : X → Atlas F} {v : X → Bank F} {a i : X → ℕ}
    (m : Fixed F g) (t : Fixed F v) (u : Fixed F a) (l : Fixed F i) :
    Fixed F (fun x => makeEnds (g x) (v x) (a x) (i x)) := by
  have z := t.snd.get (l.quot (.num 2))
  exact (fixed_showEnd m u z (.bit false)).pair
    (fixed_showEnd m u z ((l.rem (.num 2)).eq (.num 0)))

theorem paid_unitStripe (w : ι → Atlas F) (n : ι → ℕ) (d : ι → Ids)
    (h : Budget U) (sz : ∀ i, ((d i).1:ℝ) ≤ U i) :
    Paid F (fun i => (w i,n i,d i)) (fun i => unitStripe (w i) (n i) (d i)) U := by
  have x := Fixed.var (F := F) (X := Atlas F × ℕ × Ids)
  have p := Fixed.var (F := F) (X := (Atlas F × ℕ × Ids) × ℕ)
  have y := fixed_sourceEnd p.fst.fst p.fst.snd.fst (p.fst.snd.snd.snd.get p.snd)
  exact (x.snd.snd.fst.paid _ h).pair (Fixed.payTab x.snd.snd.fst
    (fixed_nilEnd.pair fixed_nilEnd) (y.pair fixed_nilEnd) _ h sz)

theorem paid_upperStripe (w : ι → Atlas F) (v : ι → Bank F) (a : ι → ℕ) (d : ι → Ids)
    (h : Budget U) (sz : ∀ i, ((d i).1:ℝ) ≤ U i) :
    Paid F (fun i => (w i,v i,a i,d i))
      (fun i => upperStripe (w i) (v i) (a i) (d i)) U := by
  have x := Fixed.var (F := F) (X := Atlas F × Bank F × ℕ × Ids)
  have p := Fixed.var (F := F) (X := (Atlas F × Bank F × ℕ × Ids) × ℕ)
  have y := fixed_makeEnds p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst
    (p.fst.snd.snd.snd.snd.get p.snd)
  exact (x.snd.snd.snd.fst.paid _ h).pair (Fixed.payTab x.snd.snd.snd.fst
    (fixed_nilEnd.pair fixed_nilEnd) y _ h sz)

/-! The cost of one pass per band is bounded using the size of
the allocated bank. No bound on individual test outcomes is needed. -/
section
variable {R : ι → ℝ}

theorem paid_sheets (w : ι → Atlas F) (v : ι → Bank F) (a : ι → ℕ)
    (h : Budget U) (t : Budget R) (c : ℕ)
    (cap : ∀ i, ((2*(v i).1.1:ℕ):ℝ) ≤ R i)
    (size : ∀ i, ((a i+1:ℕ):ℝ)*R i ≤ c*U i) :
    Paid F (fun i => (w i,v i,a i)) (fun i => sheets (w i) (v i) (a i)) U := by
  have x := Fixed.var (F := F) (X := Atlas F × Bank F × ℕ)
  have d := (x.snd.snd.inc (.num 1)).paid (fun i => (w i,v i,a i)) h
  have empty := (Fixed.num 0).pair
    ((fixed_nilEnd (X := Atlas F × Bank F × ℕ) (F := F)).pair fixed_nilEnd).empty
  apply Paid.tabulate (f := fun i j => upperStripe (w i) (v i) (a i) (upperIds (v i) (a i) j))
    h t c size d (empty.paid _ h)
  let n := fun i => a i+1
  let arg := fun j : Tick n => ((w j.1,v j.1,a j.1),j.2.val)
  have u := Paid.input (F := F) (a := arg) (T := fun i => R i.1)
  have l : Budget (fun j : Tick n => R j.1) := fun i => t _
  have g := (u.fst.snd.fst.pair (u.fst.snd.snd.pair u.snd)).seq
    (paid_upper (fun i => v i.1) (fun i => a i.1) (fun i => i.2.val) l (fun i => cap i.1))
  exact (u.fst.fst.pair (u.fst.snd.fst.pair (u.fst.snd.snd.pair g))).seq
    (paid_upperStripe _ _ _ _ l (fun i => (Nat.cast_le.mpr (Forest.sub_bound _ _)).trans
      (cap i.1)))

abbrev LayoutInput (F : Type) := (Atlas F × Bank F × ℕ) × ℕ × Source

def prepare (e : LayoutInput F) :=
  kit e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2

def putStripes (v : (ℕ × Stripe F) × Mem (Stripe F)) :=
  tab v.1.2 (v.1.1+2) (fun j => if j = 0 then v.1.2 else v.2 (j-1))

theorem paid_putStripes (e : ι → (ℕ × Stripe F) × Mem (Stripe F)) (h : Budget U)
    (size : ∀ i, (((e i).1.1+2:ℕ):ℝ) ≤ U i) :
    Paid F e (fun i => putStripes (e i)) U := by
  have x := Fixed.var (F := F) (X := (ℕ × Stripe F) × Mem (Stripe F))
  have y := Fixed.var (F := F) (X := ((ℕ × Stripe F) × Mem (Stripe F)) × ℕ)
  exact Fixed.payTab (x.fst.fst.inc (.num 2)) x.fst.snd
    ((y.snd.eq (.num 0)).by_test y.fst.fst.snd (y.fst.snd.get (y.snd.dec (.num 1)))) e h size

end

/-! One uniform program computes all stripe and middle addresses
from allocated records. Charge the full source dimension separately. -/
def extent (q : LayoutInput F) := 2*((q.1.2.1).1.1:ℝ) + 1
def time (q : LayoutInput F) :=
  ((q.1.2.2:ℝ)+1)*extent q + q.2.2.1 + 1

theorem paid_prepare (q : ι → LayoutInput F) :
    Paid F q (fun i => prepare (q i)) (fun i => time (q i)) := by
  let T := fun i => time (q i)
  let R := fun i => extent (q i)
  have z : Budget R := fun i => by dsimp [R,extent];simp
  have l (i) : (((q i).1.2.2:ℝ)+1)*R i + (q i).2.2.1 + 1 = T i := rfl
  have e (i) : 1 ≤ ((q i).1.2.2:ℝ)+1 := by simp
  have lower (i) := one_le_mul_of_one_le_of_one_le (e i) (z i)
  have h : Budget T := fun i => by rw [← l]; linarith [lower i, Nat.cast_nonneg (α := ℝ) (q i).2.2.1]
  have cap (i) : ((2*(q i).1.2.1.1.1:ℕ):ℝ) ≤ R i := by
    dsimp only [R,extent];push_cast;linarith
  have le (i) : ((q i).2.2.1:ℝ) ≤ T i := by rw [← l]; linarith [lower i]
  have far (i) : R i ≤ T i := by
    rw [← l]
    linarith [le_mul_of_one_le_left (z.nonneg i) (e i),Nat.cast_nonneg (α := ℝ) (q i).2.2.1]
  have first (i) : (roots (q i).2.2).1 ≤ T i :=
    (Nat.cast_le.mpr (Forest.sub_bound _ _)).trans (le i)
  have x := Paid.input (F := F) (a := q) (T := T)
  have a := x.fst.snd.snd
  have w := x.fst.fst
  have roots₀ := x.snd.snd.seq (paid_roots _ h le)
  have inv := roots₀.seq (paid_inverse _ h first)
  have buds := (w.pair (x.snd.fst.pair roots₀)).seq (paid_unitStripe _ _ _ h first)
  have middle := x.fst.snd.seq (paid_targets _ _ h (fun i => (cap i).trans (far i)))
  have g := x.fst.seq (paid_sheets (fun i => (q i).1.1) (fun i => (q i).1.2.1)
    (fun i => (q i).1.2.2) h z 1 cap (by
      intro i;push_cast;rw [← l];linarith [Nat.cast_nonneg (α := ℝ) (q i).2.2.1]))
  have stripes := ((a.pair buds).pair g).seq (paid_putStripes _ h (by
    intro i
    change (((q i).1.2.2+2:ℕ):ℝ) ≤ T i
    push_cast;rw [← l]
    linarith [le_mul_of_one_le_right (zero_le_one.trans (e i)) (z i),
      Nat.cast_nonneg (α := ℝ) (q i).2.2.1]))
  exact (((a.thenFixed (Fixed.var.inc (.num 1)) h).pair w).pair stripes).pair
    (middle.pair inv)

/-! The analytical table and the bounds needed for physical construction
come from one list of records on actual walls. -/
section
variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a
variable {bank : Bank F} {src : Source}
local notation "md₀" => WallOutput.lists o (readCutoff s Z t a)
local notation "q₀" => kit w bank a n src

def Banked (o : WallOutput s Z t a) (bank : Bank F) :=
  ∃ order : LinearOrder (Γ),
    letI := imposed order
    ∃ (num : Indexer (ceiling (o.lists (readCutoff s Z t a))) (staged (o.lists (readCutoff s Z t a)))) (code : (Γ) → ℕ),
      Function.Injective code ∧ along num ∧
      (∀ j, j < bank.1.1 ∧ bank.1.2 j = true ↔ ∃ p, num p = j) ∧
      ∀ p, Actual code o p (bank.2 (num p))

set_option maxHeartbeats 1200000 in
theorem Banked.realize (h : Completed A s Z)
    (good : UMP.Stored.unpack T = fundamental (HI.completed.mp h))
    (bound : 2*n ≤ N) (result : (scheduleLog T N k).1 = .hit (t,ds) a x y)
    (valid : o.Local (ds.map Step2.pivot)) (l : Starts src Z)
    (v : HI.Capture.Ready s Z t a ds w) (size : a+1 ≤ r) (g : Banked o bank) :
    Formed o (ds.map Step2.pivot) (build (q₀)) ∧ FitsKit (q₀) r (r+2*n) := by
  obtain ⟨order,input⟩ := g
  let := imposed order
  obtain ⟨num,code,inj,ord,mask,real⟩ := input
  have st : Stock bank num code (st₀) (tp₀) :=
    ⟨ord,mask,fun p => (real p).toInfo⟩
  have e₀ := st.outline l (source_wire (code := code) (o := o) v)
    (fun p => (real p).serves v)
  have f := wires (L := ceiling (md₀)) (m := staged (md₀)) (o := o) v inj
  refine ⟨⟨order,e₀.prepared f⟩,?_⟩
  let c := scheduleLog_contacts (HI.completed.mp h) good bound result
  have levels := schedule_levels (HI.completed.mp h) good bound (scheduleLog_hit result).1
  let m₁ := o.lists (cutoff c)
  have built := valid.bases c levels
  let sites := bud_sites_general (HI.completed.mp h) good bound result m₁
  have cap (i) : (ports c).start i + ceiling m₁ i ≤ 2*a+1 :=
    (Nat.add_le_add_left (ceiling_le m₁ i) _).trans (c.cutoff_cap i)
  have limits := Bands.bounds (Z := Z) (g := groupOf s Z t a) (x := groupColumn s Z t a
    (ds.map Step2.pivot)) (m := staged m₁) (tip := tp₀) (N := r+2*n) (b := 1)
    cap (HI.independent.mp h.free)
    (fun i => Classical.choice (c.paid_side levels built sites i true))
    (fun i => Classical.choice (c.paid_side levels built sites i false))
    (by omega) (by omega) (by decide) (by simpa using size)
  apply e₀.fits f (b := 1) _ _ size
  · rw [readPorts_eq c,readCutoff_eq c];exact limits.1
  · rw [readPorts_eq c,readCutoff_eq c];exact limits.2

end

/-! Only the cut records must now be supplied. The cost is measured
at the actual length of the bank, including any unused slots. -/
section
open Route
variable {z₀ : Ordinary.State F} {d₀ : ℕ} {c₀ : HI.Simulation F}

section

def specimen (c : HI.Simulation F) (z : Ordinary.State F) (d : ℕ)
    (v : Bank F) : LayoutInput F :=
  ((atlas c z d,v,d/2),z.1.pairs,z.1.rows,z.2.2)

def amount (z : Ordinary.State F) : ℝ := (z.1.rows:ℝ) * spanSize z.1

def Supplies (z : Ordinary.State F) (d : ℕ) (v : Bank F) :=
  ∃ t ds x y, (logged z d).1 = .hit (t,ds) (d/2) x y ∧
    ∃ o : WallOutput (pairsAt z.1 z.2) (unitsAt z.1 z.2) t (d/2),
      o.Local (ds.map Step2.pivot) ∧ Banked o v

omit [DecidableEq F] in
theorem brief (h : Tall z₀ d₀) : d₀/2+1 ≤ z₀.1.rows :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.square

theorem Supplies.finish {bank : Bank F} (h : Tall z₀ d₀)
    (e : Supplies z₀ d₀ bank) (c : HI.Simulation F) :
    let k := prepare (specimen c z₀ d₀ bank)
    Flexible z₀ d₀ (build k) ∧ FitsKit k z₀.1.rows (spanSize z₀.1) := by
  obtain ⟨t,ds,x,y,hit₀,o,ok,s⟩ := e
  have good := (UMP.Stored.unpack_pack (HI.initial z₀)).trans (HI.initial_eq h.valid)
  have u : Starts (z₀.1.rows,z₀.2.2) (unitsAt z₀.1 z₀.2) :=
    ⟨rfl,fun i => by simp [unitsAt,singles]⟩
  have w := s.realize h.valid good (Nat.le_add_right _ _) hit₀ ok u
    (atlas_ok c h hit₀) (brief h)
  exact ⟨receive h hit₀ ok w.1,w.2⟩

structure Generator (F : Type) [Field F] [DecidableEq F] where
  sim : HI.Simulation F
  bank : Atlas F → Bank F
  spec : ∀ z d, Tall z d → Supplies z d (bank (atlas sim z d))

def Generator.layout (g : Generator F) (z : Ordinary.State F) (d : ℕ) :=
  specimen g.sim z d (g.bank (atlas g.sim z d))

def Generator.builder (g : Generator F) : Builder F :=
  ⟨fun z d => build (prepare (g.layout z d)),fun z d h => ((g.spec z d h).finish h g.sim).1⟩

end

/-! The additional overhead of compiling the root input fits the
ordinary tariff. A supplier's record and computation bounds are separate. -/
section
variable {δ : ℝ} {g₀ : Generator F}

def Generator.Small (g : Generator F) (k : ℕ) :=
  ∀ z d, Tall z d → (d/2+1)*(g.bank (atlas g.sim z d)).1.1 ≤ k*(z.1.rows*spanSize z.1)

def Generator.Fast (g : Generator F) (δ : ℝ) :=
  Paid F (fun i : Tower F => atlas g.sim i.val.1 i.val.2)
    (fun i => g.bank (atlas g.sim i.val.1 i.val.2)) (Bands.charge δ)

omit [Field F] [DecidableEq F] in
theorem load_le (z : Ordinary.State F) : amount z ≤ HI.runTime z.1 := by
  unfold amount HI.runTime HI.prepTime
  exact_mod_cast (calc
    z.1.rows * spanSize z.1 ≤ (z.1.rows+1)*(spanSize z.1+1) := by gcongr <;> omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ (logFactor_pos _))

omit [DecidableEq F] in
theorem load_budget (δ : ℝ) (i : Tower F) :
    HI.runTime i.val.1.1 ≤ Bands.charge δ i := by
  have c : HI.runTime i.val.1.1 ≤ oneRate (2+δ) i.val.1.1 :=
    le_add_of_nonneg_left (by unfold Greedy.rate wideTime; positivity)
  exact c.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans c)
    (by exact_mod_cast i.room.pos))

omit [DecidableEq F] in
theorem extra_budget (δ : ℝ) (i : Tower F) :
    (i.width:ℝ) * HI.runTime i.val.1.1 ≤ Bands.charge δ i := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_left (by unfold Greedy.rate wideTime; positivity)

theorem Generator.Small.price (l : g₀.Small k) (h : Tall z₀ d₀) :
    time (g₀.layout z₀ d₀) ≤ ((2*k+3:ℕ):ℝ)*amount z₀ := by
  have e := l z₀ d₀ h
  have sz := brief h
  have r := h.pos
  have c : z₀.1.rows ≤ z₀.1.rows*spanSize z₀.1 :=
    Nat.le_mul_of_pos_right _ (by unfold spanSize;omega)
  unfold time extent Generator.layout specimen amount
  dsimp only
  exact_mod_cast (show (d₀/2+1)*(2*(g₀.bank (atlas g₀.sim z₀ d₀)).1.1+1) +
      z₀.1.rows+1 ≤ (2*k+3)*(z₀.1.rows*spanSize z₀.1) by
    rw [add_mul (2*k),mul_assoc 2, mul_add,← mul_assoc,mul_comm _ 2,mul_assoc 2]
    omega)

theorem Generator.Fast.builder (p : g₀.Fast δ) (l : g₀.Small k) (hδ : 0 < δ) :
    g₀.builder.Fast δ := by
  let z := fun i : Tower F => i.val.1
  let d := fun i : Tower F => i.val.2
  let q := fun i : Tower F => g₀.layout (z i) (d i)
  have b : Budget (Bands.charge δ (F := F)) := fun i => (Bands.budget hδ i).1
  have a := (paid_atlas g₀.sim z d (fun i => i.property)).mono (load_budget δ)
  have x := Paid.input (F := F) (a := Bands.input (F := F)) (T := Bands.charge δ)
  have j := x.snd.thenFixed (Fixed.var.quot (.num 2)) b
  have m := x.fst.fst
  have v : Paid F Bands.input q (Bands.charge δ) :=
    (a.pair ((a.seq p).pair j)).pair (m.fst.fst.snd.pair (m.fst.fst.fst.pair m.snd.snd))
  have le (i : Tower F) : amount (z i) ≤ Bands.charge δ i :=
    (load_le _).trans (load_budget δ i)
  have u := v.seq ((paid_prepare q).grow (2*k+3) (fun i =>
    (l.price i.property).trans (mul_le_mul_of_nonneg_left (le i) (by positivity))))
  exact u.seq ((paid_build (fun i => prepare (q i)) (fun i => (z i).1.rows)
    (fun i => spanSize (z i).1)
    (fun i => ((g₀.spec _ _ i.property).finish i.property g₀.sim).2)).mono le)

end

end

/-! Flatten the physical support records in bud order. A stage with no
candidates occupies one zero slot only below a nonempty higher stage. -/
abbrev Reply (F : Type) := Mem Bool × Sparse F
abbrev Sheet (F : Type) := ℕ × Mem (Reply F)
abbrev Depot (F : Type) := Mem (Mem (Sheet F))
abbrev Piles (F : Type) := Atlas F × Depot F × Mem ℕ

def silent (F : Type) [Field F] : Reply F := (fun _ => false,basePoint (false,0) 0)
def idle (F : Type) [Field F] : Sheet F := (0,fun _ => silent F)
def emptyItem (F : Type) [Field F] : Item F :=
  ((0,0),zeroTag,basePoint (false,0) 0,basePoint (false,0) 0)
def handle (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (i : ShellGroup s Z t a) :=
  HI.ident (lookupBud s Z t a i)

def stride (w : Atlas F) := 2*w.1.1.1+1
def findTop (stock : Depot F) (j k : ℕ) := decide (k = 0) || decide (0 < (stock j k).1)
def tops (w : Atlas F) (stock : Depot F) :=
  tab 0 w.1.1.2 (fun j => largest (findTop stock j) (fun k => (k:ℤ)) (stride w + 1))

def sizeAt (d : Piles F) (j i : ℕ) :=
  if i < d.2.2 j then max 1 (d.2.1 j (i+1)).1 else 0
def quota (d : Piles F) (l : ℕ) :=
  sizeAt d (l/stride d.1) (l%stride d.1)

def entryAt (w : Atlas F) (slot i : ℕ) (x : Reply F) : Item F :=
  let t := tagAt w slot
  ((stride w - HI.Capture.color w t,1-parity t),(true,slot,i,x.1),basePoint t 1,x.2)

def reply (x : Sheet F) (k : ℕ) := if x.1 = 0 then silent F else x.2 k
def emitItem (d : Piles F) (l k : ℕ) :=
  let z := l/stride d.1
  let i := l%stride d.1
  entryAt d.1 z i (reply (d.2.1 z (i+1)) k)

def bins (w : Atlas F) := w.1.1.2 * stride w
def flatten (d : Piles F) : Bank F :=
  let z := Concat.cat (emptyItem F) (quota d) (emitItem d) (bins d.1)
  ((z.1,fun _ => true),z.2)
def arrange (w : Atlas F) (stock : Depot F) : Bank F :=
  flatten (w,stock,tops w stock)

def Relays (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (z : Reply F) (R : UMP.Selection n) (v : (Λ) → F) :=
  (∀ i : Fin n, z.1 i.val = true ↔ i ∈ R) ∧ Codes s Z t a z.2 v

def OnList (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (x : Sheet F) (l : List (UMP.Selection n)) (v : UMP.Selection n → (Λ) → F) :=
  x.1 = l.length ∧ ∀ i (h : i < l.length), Relays s Z t a (x.2 i) l[i] (v l[i])

end NR53.Ladder.Wall
