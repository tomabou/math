import NR53.WideLabTaskSlots
import NR53.RecoverySlots

/-! D.3. Each pass charges each actual subtree at most once. Unused directions carry no child call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}
namespace Blocks
variable {c : Directory} {a : Fin N}
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Task F} {w : Mem ℝ}
variable {d : J → Task F} {k₀ : J → Mem ℝ}

theorem Layout.charges (r : Layout q.1.1 h L p s) (w : Mem ℝ) (b : Bool) :
    ∑ j : Fin ((board q).n b), price q w b j.val ≤ ∑ i, max 0 (w (h i).val) := by
  let f := fun a : V × Bool => if a.2 then max 0 (w (h a.1).val) else 0
  let k : Fin ((board q).n b) → V × Bool := r.labels.key b
  have y : ∀ j : Fin ((board q).n b), price q w b j.val = f (k j) := by
    intro j
    have e : mark h (k j) = (board q).atSlot b j.val := r.labels.label j
    have z : (board q).active b j.val = (k j).2 := by
      rw [Deck.active,← e]; exact r.site _ _
    unfold price
    rw [z,← e]
    unfold f mark
    split <;> rfl
  simp_rw [y]
  have inj : Function.Injective k := r.labels.injective b
  rw [← sum_image inj.injOn]
  have v : ∑ a, f a = ∑ i, max 0 (w (h i).val) := by
    simp [Fintype.sum_prod_type,f]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
    intro a _ _;unfold f;split <;> simp)).trans_eq v

/-! D.3. A rectangular envelope in the actual row count and number of cut branches pays for the pass, even when the column count is arbitrary. -/
section
variable {r U : ℕ} {t : ℝ}

theorem Stored.envelope (v : Stored δ q w h L p s Q A) (d : 0 < δ)
    (u : (rows q.1.1).card + 2*Fintype.card V + 1 ≤ r)
    (y : 3*N+1 ≤ U) (z : m ≤ U)
    (l : target δ r U + ∑ i, max 0 (w (h i).val) ≤ t) : Room δ q w t := by
  have e := v.positions
  have f := Fintype.card_le_of_injective h e.inj
  rw [Fintype.card_fin] at f
  have n : ∀ b, (board q).n b = Fintype.card V := e.slots v.outside
  have g : (board q).1 = N+N := e.dim
  have a : (board q).t true ≤ r := by
    have k : (board q).t true ≤ (rows q.1.1).card + Fintype.card V + (board q).n true :=
      e.tall
    rw [n] at k;omega
  have s₀ : ∀ b, (board q).t b ≤ U := by
    intro b
    have k : (board q).t b ≤ (board q).1 + (board q).n b := e.unique.size b
    rw [n,g] at k;omega
  have l₀ : target δ r U ≤ t := (le_add_of_nonneg_right (sum_nonneg
    (fun i _ => le_max_left _ _))).trans l
  have a₀ : 0 < r := by omega
  have b₀ : 0 < U := by omega
  have box (i j : ℕ) (u : i ≤ r) (v : j ≤ U) : (i:ℝ)*j ≤ t :=
    (mul_le_mul (Nat.cast_le.mpr u) (Nat.cast_le.mpr v)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ((target_area d a₀).trans l₀)
  refine ⟨fun b => ⟨(target_one d a₀ b₀).trans l₀,?_,?_,?_⟩,
    box _ _ a (s₀ _),fun b => ?_,?_⟩
  · simpa using box 1 _ a₀ (show (board q).1 ≤ U by omega)
  · simpa using box 1 _ a₀ (s₀ b)
  · simpa using box _ ((board q).1+1) (show (board q).n b ≤ r by rw [n];omega) (by omega)
  · have k := WideChoice.increase (s:=9/4+δ) (by linarith)
      (show (board q).n b ≤ r by rw [n];omega) (s₀ b)
    apply (add_le_add _ (e.charges w b)).trans l
    exact k.trans ((le_mul_of_one_le_right (WideChoice.nonneg ..)
      (Nat.one_le_cast.mpr (logFactor_pos r))).trans
      (le_mul_of_one_le_right (mul_nonneg (WideChoice.nonneg ..) (by positivity))
        (Nat.one_le_cast.mpr (logFactor_pos U))))
  · rw [v.count,mul_comm]
    simpa using box ((board q).n true+1) _ (by rw [n];omega) z

end

/-! D.3. The empty forest is handled by an actual test, making the same procedure uniform in the set of virtual leaves. -/
def needed (q : Task F) : Bool := decide (0 < (board q).n true)
def extract (solver : Book.Solver F) (q : Task F) :=
  if needed q then commit solver q else Pool.noneChosen

def Admitted (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (q : Task F) (t : ℝ) : Prop :=
  ∃ w, Room δ q w t ∧ (needed q = true → Ready solver C q w)

theorem Stored.admission (v : Stored δ q w h L p s Q A)
    (e : Book.HandlesTime δ solver C) (d : 0 < δ) {r U : ℕ} {t : ℝ}
    (u : (rows q.1.1).card + 2*Fintype.card V + 1 ≤ r)
    (y : 3*N+1 ≤ U) (z : m ≤ U)
    (l : target δ r U + ∑ i, max 0 (w (h i).val) ≤ t) :
    Admitted δ solver C q t := by
  refine ⟨w,v.envelope d u y z l,fun k => ?_⟩
  have a : 0 < (deck q.1.1).n true := of_decide_eq_true k
  rw [v.positions.slots v.outside] at a
  let _ := Fintype.card_pos_iff.mp a
  exact v.ready e d

/-! D.3. A single mask program with a proof of both output and time from the same run. -/
theorem paid_extract (e : 0 < δ) (v : ∀ i, Admitted δ solver C (d i) (T i)) :
    Paid F d (fun i => extract solver (d i)) T := by
  choose w h a using v
  have b : Budget T := fun i => ((h i).limit true).one
  have u : Paid F d d T := .input
  have count := u.fst.fst.seq (paid_deck (fun i => (d i).1.1) (fun i => (h i).limit true))
  have names := count.seq (Deck.paid_heads _ (fun i => (h i).limit true))
  have test : Paid F d (fun i => needed (d i)) T :=
    names.fst.thenFixed ((Fixed.num 0).lt Fixed.var) b
  unfold extract
  refine Paid.choose b test ?_ ?_
  · exact paid_commit (fun i => h i.val) (fun i => a i.val i.property) e
  exact (Fixed.bit false).empty.paid _ (fun i => b i.val)

/-! D.3. Pairwise disjoint cut subtrees pay a single P.13 fund, even if one of them is the root. -/
section
variable {z : Region} {branch : V → z.H}

theorem cut_time (d : 0 < δ) (b : ∀ i j, i ≠ j → Disjoint (z.S (branch i)) (z.S (branch j)))
    (p : ∀ i, (z.S i).Nonempty) :
    ∑ i, (z.atNode (branch i)).time δ ≤ constantFor δ * target δ z.m z.N := by
  let f := fun i => Recovery.below z.S (branch i)
  have a : (↑(univ : Finset V) : Set V).PairwiseDisjoint f := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨r,h⟩ := p x
    exact disjoint_left.mp (b i j ne) (mem_below.mp u h) (mem_below.mp v h)
  let g := deposit δ z.M z.S z.Y
  change ∑ i, ∑ y ∈ f i, g y ≤ _
  rw [← sum_biUnion a]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => zero_le_one.trans (deposit_one d z.M z.S z.Y j))).trans
    ((total d z.cuts z.small).trans (global_bound d (mass_pos _)))

/-! D.3. The entry pages use a common recovery book. Estimates and location choices are logical data only. -/
structure Catalogue (q : Task F) (z : Region) (branch : V → z.H)
    (h : V → Fin N) (L : V → Set (Fin N)) (p s : V → Fin N → ℤ)
    (Q : V → Tagged F (Fin N) (Fin m)) (A : Form F (Fin N → F)) : Prop where
  positions : Layout q.1.1 h L p s
  outside : Outside q.1.1 A q.1.2
  count : q.2.1 = m
  apart : ∀ i j, i ≠ j → Disjoint (z.S (branch i)) (z.S (branch j))
  axes : ∀ i j, i ≠ j → Disjoint (L i) (L j)
  valid : ∀ i, (z.S i).Nonempty
  visit : ∀ i, let y := q.2.2 (h i).val
    ∃ (P : Tagged F (Fin N) (Fin m)), ∃ S p₀ s₀ a l M Z G,
      CutInput.Issued y P (z.atNode (branch i)) (L i) S p₀ s₀ a (h i) l M Z G ∧
      p i = switch a p₀ ∧ s i = switch a s₀ ∧ Q i = sent P p₀ s₀ a (h i) M Z G

def reserve (q : Task F) (δ : ℝ) (z : Region) (branch : V → z.H) (h : V → Fin N) : Mem ℝ :=
  fun j => ∑ i, if (h i).val = j then (q.2.2 j).bill δ (z.atNode (branch i)) else 0

/-! D.3. Assign a page price and its sparse multiplication count to its unique physical pin. -/
namespace Catalogue
variable (v : Catalogue q z branch h L p s Q A)

section

include v

theorem identifies (δ : ℝ) (i : V) :
    reserve q δ z branch h (h i).val = (q.2.2 (h i).val).bill δ (z.atNode (branch i)) := by
  unfold reserve
  rw [sum_eq_single i]
  · exact ite_eq_left rfl
  · intro j _ ne
    exact ite_eq_right fun e => ne (v.positions.inj (Fin.ext e))
  simp

theorem stored (δ : ℝ) :
    Stored δ q (reserve q δ z branch h) h L p s Q A := by
  refine ⟨v.positions,v.outside,v.count,fun i => ?_⟩
  obtain ⟨P,S,p₀,s₀,a,l,M,Z,G,e,u,t,y⟩ := v.visit i
  exact ⟨P,_,S,p₀,s₀,a,l,M,Z,G,e,u,t,y,(v.identifies δ i).ge⟩

theorem charge (d : 0 < δ) (i : V) :
    max 0 (reserve q δ z branch h (h i).val) =
      (((q.2.2 (h i).val).1.1.N:ℝ)+1)*(((q.2.2 (h i).val).1.1.width:ℝ)+1) + (z.atNode (branch i)).time δ := by
  rw [v.identifies,CutInput.bill,SparseMap.charge,max_eq_right]
  exact add_nonneg (by positivity) (zero_le_one.trans ((z.atNode _).time_pos d))

end

/-! D.3. Each physical axis is visited inside a single leaf. No sum of the numbers of distinct historical pins is bounded here. -/
section

include v

theorem volume :
    ∑ i, ((q.2.2 (h i).val).1.1.N + 1) ≤ 2*N := by
  classical
  let idx := fun x : Σ i, ↥(L i) => x.2.val
  have inj : Function.Injective idx := by
    rintro ⟨i,a,u⟩ ⟨j,b,t⟩ e
    change a = b at e
    subst b
    obtain rfl : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (v.axes i j ne) u t
    rfl
  have card := Fintype.card_le_of_injective idx inj
  rw [Fintype.card_sigma,Fintype.card_fin] at card
  have z : ∀ i, (q.2.2 (h i).val).1.1.N = Fintype.card (↥(L i)) := by
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := v.visit i
    exact e.stored.cells.count
  have n := Fintype.card_le_of_injective h v.positions.inj
  rw [Fintype.card_fin] at n
  simp_rw [z]
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

end

/-! D.3. The total work uses one ambient rectangular allowance whenever each leaf individually has at most a row budget of distinct output pins. -/
section

include v

theorem total_time (d : 0 < δ) {r U : ℕ} (R : z.m ≤ r) (W : z.N ≤ U)
    (size : 2*N ≤ U) (sparse : ∀ i, (q.2.2 (h i).val).1.1.width + 1 ≤ r) :
    target δ r U + ∑ i, max 0 (reserve q δ z branch h (h i).val)
      ≤ (constantFor δ + 2)*target δ r U := by
  have p : 0 < r := (mass_pos _).trans_le R
  have nt : 0 ≤ constantFor δ := by
    have a : 0 ≤ NR53.Recovery.factor δ := zero_le_one.trans (one_factor d)
    unfold constantFor;positivity
  have t := (cut_time d v.apart v.valid).trans
    (mul_le_mul_of_nonneg_left (target_mono d R W) nt)
  let n := fun i => ((q.2.2 (h i).val).1.1.N:ℝ)+1
  let w := fun i => ((q.2.2 (h i).val).1.1.width:ℝ)+1
  have a : ∑ i, n i ≤ U := by
    unfold n;exact_mod_cast v.volume.trans size
  have k : ∑ i, n i * w i ≤ target δ r U := by
    calc
      _ ≤ ∑ i, n i * (r:ℝ) := sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (by unfold w;exact_mod_cast sparse i)
          (by unfold n;positivity))
      _ = (r:ℝ) * ∑ i, n i := by rw [← sum_mul,mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans (target_area d p)
  simp_rw [v.charge d]
  rw [sum_add_distrib]
  unfold n w at k
  linarith only [k,t]

end

end Catalogue

end

/-! D.3. Sizing conditions mention only the physical table, the saved book, and the number of changed columns across the whole period. -/
structure Sized (q : Task F) (z : Region) (h : V → Fin N) (r U : ℕ) : Prop where
  low : z.m ≤ r
  span : z.N ≤ U
  mask : q.2.1 ≤ U
  axes : 3*N+1 ≤ U
  top : (rows q.1.1).card + 2*Fintype.card V + 1 ≤ r
  sparse : ∀ i, (q.2.2 (h i).val).1.1.width + 1 ≤ r

def Permit (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (q : Task F) (r U : ℕ) :=
  Admitted δ solver C q ((constantFor δ + 2)*target δ r U)

theorem Catalogue.permit {z : Region} {branch : V → z.H} {r U : ℕ}
    (v : Catalogue q z branch h L p s Q A) (k : Sized q z h r U)
    (d : 0 < δ) (e : Book.HandlesTime δ solver C) :
    Permit δ solver C q r U :=
  (v.stored δ).admission e d k.top k.axes (v.count ▸ k.mask)
    (v.total_time d k.low k.span (by have := k.axes;omega) k.sparse)

theorem paid_end {r U : J → ℕ}
    (e : 0 < δ) (v : ∀ i, Permit δ solver C (d i) (r i) (U i)) :
    Paid F d (fun i => extract solver (d i)) (fun i => target δ (r i) (U i)) := by
  obtain ⟨k,u⟩ := exists_nat_gt (constantFor δ + 2)
  exact (paid_extract e v).grow k fun i => mul_le_mul_of_nonneg_right u.le (target_nn ..)

end Blocks

end NR53.Wedge.Spin.Deferred
