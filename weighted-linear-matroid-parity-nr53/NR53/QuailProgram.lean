import NR53.QuailEntry
import NR53.QuailFit
import NR53.BookFixed

/-! A directory of pages and boundary programs sharing one input encoding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
open Pins
variable {F : Type} [Field F] [DecidableEq F] {J K : Type*}

section
variable (x : J → Entry F) (y : K → EndPoint F)
variable {A : J → ℝ}

def roll (a : 2 < s) (b : ∀ i, 0 ≤ A i) : Stem F (Book F) J K where
  region i := (x i).zoneOf
  arg i := (x i).raw
  terminal k := (y k).raw
  heavy i := Book.heavy (x i).raw
  data i := (x i).data
  price i := (x i).due s (A i)
  nn i _ := transfer_nn a (b i) _ _ _

def ledger (s : ℝ) (A : J → ℝ) : Accounts F J K where
  rows i := (x i).rows
  width i := (x i).width
  prepaid i := (x i).prepaid
  degree i := (x i).degree
  base := Sum.elim (fun i => allowance s (x i).width (A i) (x i).depth (x i).rows (x i).prepaid)
    (fun k => (y k).bill)
  tip k := (y k).result

def output : J ⊕ K → Return F → Prop :=
  Sum.elim (fun i => (x i).claim) (fun k o => o = (y k).result)

theorem asked (a : 2 < s) (b : ∀ i, 0 ≤ A i) (i : J) (j : (x i).V) (v : Mem F) :
    (roll x y a b).ask i ((x i).tip j).val v = (x i).slot j v := by
  refine Prod.ext ?_ rfl
  change (x i).data.2.2.1 ((x i).data.1.owner ((x i).tip j).val) = _
  rw [(x i).job.owner]
  rfl

end

/-! An edge either descends in depth, or supplies a paid boundary answer. -/
structure Entry.Relay (x : Entry F) (i : x.V) (v : Mem F) (t : Entry F) : Prop where
  raw : t.raw = x.slot i v
  depth : t.depth < x.depth
  seed : initial t.raw = initial x.raw
  labels : count t.raw = count x.raw
  width : t.width ≤ x.width
  charge : t.prepaid = 0
  small : t.rows ≤ x.amount i
  reply : ∀ o, t.claim o → returned x.c i v o

structure Entry.Strike (x : Entry F) (i : x.V) (v : Mem F) (t : EndPoint F) (B : ℝ) : Prop where
  raw : t.raw = x.slot i v
  labels : count t.raw = count x.raw
  small : t.bill ≤ (x.width:ℝ)+(x.amount i:ℝ)*x.width*B
  reply : returned x.c i v t.result

def Linked (x : J → Entry F) (y : K → EndPoint F) (A : J → ℝ) :=
  ∀ i j v, test (x i).c j v →
    (∃ t, A t = A i ∧ (x i).Relay j v (x t)) ∨ (∃ k, (x i).Strike j v (y k) (A i))

theorem zone_lt {m m' D D' : ℕ} {a' : 0 < m'} {a : 0 < m}
    {b : D ≤ m} {c : D' ≤ m'} (e : m' = m) (h : 0 < D') (k : D' < D) :
    (zone m' D' a' c).level < (zone m D a b).mid := by
  subst m'
  exact zone_down a b c h k

theorem child_time (a : 2 < s) (b : 0 ≤ B) {x t : Entry F}
    {i : x.V} {v : Mem F} (e : x.Relay i v t) :
    allowance s t.width B t.depth t.rows t.prepaid ≤
      transfer s x.width B x.depth (x.amount i) := by
  rw [e.charge]
  apply (cover_child a b e.depth e.small).trans
  have k := e.width
  have f := unitFee_nn a
  unfold transfer rate
  gcongr
  exact logFactor_mono (Nat.mul_le_mul_left _ k)

theorem final_time (a : 2 < s) (w N D : ℕ) :
    (N:ℝ) + (w:ℝ)*N*B ≤ transfer s N B D w := by
  rw [transfer,mul_assoc]
  have p := unitFee_nn a
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      (by positivity))

/-! Implement each actual request and derive its time transfer and rank decrease. -/
section
variable {x : J → Entry F} {y : K → EndPoint F}
variable {A : J → ℝ}

def Linked.network (l : Linked x y A) (a : 2 < s) (b : ∀ i, 0 ≤ A i) :
    Network (roll x y a b) (ledger x y s A) (output x y) where
  leaf _ := rfl
  layer i := {
    V := (x i).V, c := (x i).c, tip := (x i).tip, job := (x i).job
    actual := (x i).actual
    step := by
      intro j v h
      have k : (roll x y a b).price i ((x i).tip j).val =
          transfer s (x i).width (A i) (x i).depth ((x i).amount j) :=
        congrArg (transfer s (x i).width (A i) (x i).depth) (share_of (x i).job.tip (x i).amount j)
      rcases l i j v h with ⟨t,r,e⟩|⟨t,e⟩
      · exact ⟨.inl t,e.raw.trans (asked x y a b i j v).symm,
          zone_lt (c:=(x t).limit) (b:=(x i).limit) e.seed (x t).positive e.depth,e.width,
          (congrArg (fun u => allowance s (x t).width u (x t).depth (x t).rows (x t).prepaid) r).le.trans
            ((child_time a (b i) e).trans_eq k.symm),e.labels,e.reply⟩
      refine ⟨.inr t,e.raw.trans (asked x y a b i j v).symm,
        gate_pos _ _ _,Nat.zero_le _,
        (e.small.trans (final_time a _ _ _)).trans_eq k.symm,e.labels,?_⟩
      intro o d
      change o = (y t).result at d
      exact d.symm ▸ e.reply }

end

/-! Pay for the pending-page expansion and the full search, on the actual raw input. -/
section
open Book
variable {x : J → Entry F}

theorem area_le (s : ℝ) (m N u : ℕ) : area m N ≤ own s m N u := by
  have q : 1 ≤ factor s := le_trans (by norm_num) (factor_low s)
  apply le_trans _ (le_mul_of_one_le_left _ q)
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (excess_nn ..))
  exact (show 0 ≤ (m:ℝ)*N by positivity).trans (enough ..)

theorem fetch_bound (s : ℝ) (t : Entry F) (f : t.Fit) (h : t.Loaded) :
    shortBill (loadPage t.raw) ≤ 6500*t.localBill s :=
  (selection_cost f.shape.pos f.shape.le h.height h.width h.size h.span).trans
    (mul_le_mul_of_nonneg_left (area_le ..) (by positivity))

theorem load_time (s : ℝ) (f : ∀ i, (x i).Fit) (h : ∀ i, (x i).Loaded) :
    Paid F (fun i => (x i).raw) (fun i => loadPage (x i).raw) (fun i => (x i).localBill s) := by
  let a := fun i => (x i).raw
  let T := fun i => (x i).localBill s
  have g : Budget T := fun i => budget s _ (f i).shape.pos (f i).shape.le
  have q := Fixed.var (F:=F) (X:=Argument F)
  have d := (fixed_page q).fst.snd.snd.neg.both ((fixed_sheet q).fst.eq (.num 0))
  apply Paid.split (p:=fun i => pending (a i)) g (d.paid a g)
  · let L := {i // pending (a i) = true}
    have b : Budget (fun i : L => T i) := fun i => g i
    have c := paid_expand (fun i : L => a i) (T:=fun i : L => T i) (fun i =>
      ((h i).area i.property).trans ((mul_le_mul_of_nonneg_right
        (by norm_num : (16:ℝ) ≤ 136) (by positivity)).trans (room ..)))
    exact ((Paid.input.pair c).thenFixed fixed_write b).congr fun i => (loaded i.property).symm
  exact Paid.input.congr fun i => (stable i.property).symm

theorem preparation (s : ℝ) (f : ∀ i, (x i).Fit) (h : ∀ i, (x i).Loaded) :
    Paid F (fun i => (x i).raw) (fun i => (x i).data) (fun i => (x i).localBill s) := by
  have k := short_paid (fun i => loadPage (x i).raw) (fun i => (h i).exact)
  exact ((load_time s f h).seq (k.grow 6500 (fun i => by
    simpa only [Function.comp_apply,Nat.cast_ofNat] using fetch_bound s (x i) (f i) (h i)))).congr
      fun i => (h i).get.symm

end

/-! Sum all costs of the physical layer over its two arrays and verify the recursive program hypotheses. -/
section

structure Opened (x : J → Entry F) (y : K → EndPoint F) : Prop where
  fit : ∀ i, (x i).Fit
  tip : Paid F (fun k => (y k).raw) (fun k => (y k).result) (fun k => (y k).bill)
  funded : Budget (fun k => (y k).bill)
  select : ∃ f : Book.Argument F → Bool, Fixed F f ∧
    (∀ i, f (x i).raw = true) ∧ ∀ k, f (y k).raw = false

variable {x : J → Entry F} {y : K → EndPoint F} {A : J → ℝ}

theorem Entry.positions {t : Entry F} (v : t.Fit) :
    t.data.1.n true + t.data.1.n false ≤ 8*t.rows := by
  change (t.pool true).n + (t.pool false).n ≤ _
  rw [v.shape.same]
  exact v.shape.short

theorem Opened.cost (v : Opened x y) (a : 2 < s) (b : ∀ i, 0 ≤ A i)
    (p : Paid F (fun i => (x i).raw) (fun i => (x i).data) (fun i => (x i).localBill s)) :
    Costed (roll x y a b) (ledger x y s A) s where
  prepare := p
  tip := v.tip
  funded := v.funded
  select := v.select
  lengths i := (v.fit i).shape
  labels i := (v.fit i).labels
  span i := (v.fit i).span
  axes i := (v.fit i).axes
  rank i := zone_inner ((x i).positive.trans_le (x i).limit) (x i).limit (v.fit i).rank
  degree i := (v.fit i).degree
  total i := allocation a (b i) (x i).width (x i).positive (x i).prepaid
    (Entry.positions (v.fit i)) (sum_shares (x i).data.1 (x i).tip (x i).fits)
  initial i := (zone_size ((x i).positive.trans_le (x i).limit) (x i).limit).symm

end

/-! One uniform program for every size and terminal tariff. The chosen mask in the time bound is its actual return. -/
section
variable {x : J → Entry F} {y : K → EndPoint F} {A : J → ℝ} {δ : ℝ}

def Entry.elapsed (t : Entry F) (s B : ℝ) (o : Return F) :=
  allowance s t.width B t.depth t.rows t.prepaid + stake s t.width (chosen (count t.raw) o.2.2).card

theorem Linked.program (l : Linked x y A) (v : Opened x y) (p : 0 < δ) (b : ∀ i, 0 ≤ A i)
    (u : Paid F (fun i => (x i).raw) (fun i => (x i).data)
      (fun i => (x i).localBill (9/4+δ))) :
    ∃ (c : Code F (Book.Argument F) (Return F)) (C : ℕ), ∀ i, ∃! o : Return F × ℕ,
      Returns c (x i).raw o.1 o.2 ∧ (x i).claim o.1 ∧
      (o.2:ℝ) ≤ C * (x i).elapsed (9/4+δ) (A i) o.1 := by
  have a : (2:ℝ) < 9/4+δ := by linarith
  exact (l.network a b).program p (v.cost a b u) Book.empty

end

end NR53.Recovery.Upper
