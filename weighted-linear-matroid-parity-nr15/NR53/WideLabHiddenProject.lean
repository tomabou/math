import NR53.WideLabHiddenSource
import NR53.CollectPaid
import NR53.TieLabGaugeTrim
import NR53.PrintSource
import NR53.TieLabObserveGrant
import NR53.WideLabPortraitAction
import NR53.PeelCosts
import NR53.WideLabPassagePay

/-! Match the physical hidden postorder product against every column of the specified inverse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader
open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

structure Frame (n : ℕ) (root : Fin n → Fin n) (π p s : Fin n → ℤ)
    (κ : Replace.Packet F) (L : Set (Fin n)) (T : Fin n → Fin n → F) : Prop where
  saved : ∃ (α : Spin.Structure (Fin n)) (P₀ : FamilyOut F (Fin n))
      (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)),
    α.zone = L ∧ respects root α ∧ κ.1 = α.nodes ∧
    Kept (orderTag n κ).Known false 0 α π p s P₀ A₀ ∧
    ∀ i, mat A₀ (T i) = axis F i

theorem recorded (q : Verified x C root s) (z : r ≤ n) (b : x.1.1.1.1.1 = (n,r))
    (e : s = tones n r) (h : Projection.Inverse x C root r D H T) :
    let a := tables n r D H x
    let y := keep a x
    Frame n root (leafPrice n y) (due n a) s (Collect.extract (Roll.layer y)) (area n a) T := by
  let a := tables n r D H x
  let y := keep a x
  obtain ⟨U,v,g⟩ := directory q z b e D H
  obtain ⟨w,_⟩ := Collect.records (T:=U) (b₀:=Collect.start (Roll.layer y))
    q.pairs q.odd (held q z b e D H) (fun j u => (g j u).1)
    (fun j u => (g j u).2.1) (fun j u => (g j u).2.2.2) (Nat.lt_succ_self _)
  rw [whole q z D H] at w
  obtain ⟨_,β,P,A₀,len,zone,d₀,_,k₀,_,g₀⟩ := w
  have k := k₀ _ (.refl _)
  have h₀ := k.taped.built
  have length : (Collect.extract (Roll.layer y)).1 = β.nodes := by
    change 0 + β.nodes = (Collect.extract (Roll.layer y)).1 at len
    rwa [zero_add,eq_comm] at len
  refine ⟨β,P,A₀,zone,d₀,length,k,?_⟩
  intro i
  by_cases f : inVirtual a i.val = true
  · obtain ⟨j,d,c,m⟩ := (in_virtual q z).mp f
    have t : j ∈ roots n a :=
      ⟨(in_virtual q z).mpr ⟨_,_,c,c.1.held⟩,(same q z c c.1.held).1⟩
    have t₁ := (g j t).2.1
    rw [group_eq q z c] at t₁
    have g₁ : Phys.Tree C root (past x d) j (cell x d j) v := by
      refine t₁.change ?_ (fun _ _ => rfl)
      intro k m
      exact .inl (congrArg Prod.snd (same q z c m).2.2.2)
    refine Eq.trans (((h i).inside c m).same (M:=mat A₀) (N:=colsMap v) ?_)
      ((h i).back c m v g₁)
    intro l h₁
    rw [colsMap_axis]
    have y₁ := g₀.axis_at l ((in_virtual q z).mpr ⟨_,_,c,h₁⟩)
    rw [basisElt,h₀.axis] at y₁
    simpa only [first_atom] using congrArg firstVec y₁
  rw [(h i).plain f]
  have u : i ∉ β.zone := by rw [zone];exact f
  have g₁ := h₀.confined.keep u
  rw [basisElt,h₀.axis] at g₁
  simpa only [first_atom] using congrArg firstVec g₁

/-! Only genuine paired leaves carry two-axis changes. Fix every complementary axis when defining the colour-preserving partner function. -/
section
open Ordinary Phase

def Matched (x : Cabinet F) (root : Fin n → Fin n) (s : Fin n → ℤ) :=
  ∀ i : Fin n, 0 < (x.2 i.val).2.1 → ∀ j, root i = root j → s i = s j

theorem matched [NeZero n] {r p : ℕ} {S : Selection r}
    {τ : Reprice.Task (Ordinary.Name p S) n}
    (t : Twin (layout τ) s)
    (off : ∀ i : Fin n, i ∉ Set.range (layout τ).leg → (x.2 i.val).2.1 = 0) :
    Matched x (Recording.label τ) s := by
  intro i h j e
  have f : i ∈ Set.range (layout τ).leg := by
    by_contra u
    exact h.ne' (off _ u)
  obtain ⟨k,l⟩ := (on_leg _).mp f
  have d := ((Repair.Actual.Gauge.names τ _ _).mp e).symm.trans l
  have y : s (τ.fst (.inl k)) = s (τ.snd (.inl k)) := t k
  rcases τ.pairs i l with v|v <;> rcases τ.pairs j d with w|w <;>
    rw [v,w] <;> first | rfl | exact y | exact y.symm

theorem Matched.same (u : Matched x root s) (q : Verified x C root s) (v : r ≤ n) :
    let a := tables n r D H x
    ∀ i ∈ area n a, ∀ j ∈ area n a, root i = root j → s i = s j := by
  intro a i h j _ e
  obtain ⟨_,_,c,g⟩ := (in_virtual q v).mp h
  exact u i ((Nat.zero_le _).trans_lt (q.members c.1 g).1) j e

open Repair.Actual.Gauge Spin.Fold

def twin (τ : Reprice.Task X n) (γ : Fin n → Bool) (i : Fin n) :=
  if γ (peer τ i) = γ i then peer τ i else i

theorem painted (τ : Reprice.Task X n) (γ : Fin n → Bool) (i : Fin n) :
    γ (twin τ γ i) = γ i := by
  unfold twin
  split <;> first | assumption | rfl

theorem pairings [NeZero n] {xs : List (Slip F (Fin n))}
    (v : Ledger xs α π p (signs γ) P₀ A₀) (w : respects (Recording.label τ) α)
    (u : ∀ i ∈ α.zone, ∀ j ∈ α.zone, Recording.label τ i = Recording.label τ j →
      signs γ i = signs γ j) :
    Partners (twin τ γ) (twos xs) := by
  intro b h
  obtain ⟨t,g,d⟩ := pair_slips v w b h
  obtain ⟨a,l⟩ := v.under b (List.mem_filter.mp h).1
  have c := u _ (l a) _ (l (by rw [t];exact Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (partners τ b.center)
  have e : γ (peer τ b.center) = γ b.center := by
    cases k : γ b.center <;> cases f : γ (peer τ b.center) <;> simp [signs,k,f] at c ⊢
  have y : twin τ γ b.center = peer τ b.center := ite_eq_left e
  rw [y]
  exact ⟨t,g,by simp [twin,e,peer_next]⟩

end

/-! Remove two-axis steps, retaining the actual sparse basis change and the inverse columns of the original product. -/
section
open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}

structure Shot (γ : Fin n → Bool) (κ : Replace.Packet F)
    (R : Reduce.Peel.State F) (p : Fin n → ℤ) (T : Fin n → Fin n → F) : Prop where
  trace : Reduce.Peel.Trace n κ R.1
  book : ∃ (β : Spin.Structure (Fin n)) (P₀ : FamilyOut F (Fin n))
      (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
      (M : (Fin n → F) →ₗ[F] (Fin n → F)) (μ : Fin n → Fin n) (Q : Fin n → F × F),
    R.1.1 = β.nodes ∧ β.uniform (signs γ) ∧
    Kept (orderTag n R.1).Known false 0 β (Gauge.rawFee n R.2.2) p (signs γ) P₀ A₀ ∧
    Reduce.Peel.Good μ Q R.2.1 ∧ (∀ i, γ (μ i) = γ i) ∧
    mat A₀ = Gauge.relabel M (Gauge.byPair μ Q) ∧ ∀ i, M (T i) = axis F i

set_option maxHeartbeats 1200000 in
theorem Frame.shot [NeZero n] (h : Frame n (Recording.label τ) π p (signs γ) κ Y T)
    (u : ∀ i ∈ Y, ∀ j ∈ Y, Recording.label τ i = Recording.label τ j →
      signs γ i = signs γ j) :
    Shot γ κ (Gauge.fresh κ π) p T := by
  obtain ⟨α,P,A₀,l,a,k,t,m⟩ := h.saved
  subst Y
  have f := sign_odd γ
  obtain ⟨xs,o,_,r,β,U,b,e,_⟩ := Fold.ByOwner.forest t f
  obtain ⟨j,A,E,g,v,w,y⟩ := Fold.ByOwner.strip b f
  have old := k.trans o.symm
  have z := Reduce.stack r old
  have g₀ := Gauge.lift_respects e.toSimilar a
  have d := pairings b g₀ (by rw [e.zone];exact u)
  let R := Gauge.fresh κ π
  have h₀ : Reduce.Peel.Gathers (twin τ γ) (Fold.fold xs) π R :=
    Reduce.Peel.gather z d (fun i => pad_axis _ _ _)
  have c : Gauge.rawFee n R.2.2 = posted (Fold.fold xs) π := funext h₀.2.2
  have s := (e.trans g).flat (a.charge u)
  refine ⟨⟨xs,⟨old,r⟩,h₀.1⟩, j,U,A,mat A₀,twin τ γ,_,h₀.1.1.trans v.length,
    s,?_,h₀.2.1,painted τ γ,Gauge.new_map w d y rfl,m⟩
  change Kept _ _ _ _ (Gauge.rawFee n R.2.2) _ _ _ _
  rw [c]
  exact v.kept h₀.1.2

/-! An empty exchange and a zero outside form satisfy every precondition used for the compressed primal product. -/
def zeroForm (F : Type) [Field F] (n : ℕ) : Form F (Fin n → F) :=
  ⟨0,fun _ => rfl⟩

theorem empty_job [NeZero n] (a : R.1.1 = β.nodes) (b : β.uniform (signs γ))
    (t : Kept (orderTag n R.1).Known false 0 β (Gauge.rawFee n R.2.2) p (signs γ) P₀ A₀) :
    Postorder.Prepared (Retie.job n R.1 R.2.2) (Equiv.refl (Fin n)) false β
      (Gauge.rawFee n R.2.2) p (signs γ) P₀ A₀ (zeroForm F n) [] [] := by
  refine ⟨t,a,?_,Retie.sign_odd _,b,?_,fun _ _ _ => rfl,Retie.closed_empty _,.nil,
    fun _ h => False.elim (List.not_mem_nil h),.nil,fun _ h => False.elim (List.not_mem_nil h),
    by simp,?_⟩
  · refine ⟨fun _ => rfl,fun i => iff_of_false Bool.false_ne_true List.not_mem_nil,?_⟩
    intro i h
    exact False.elim (List.not_mem_nil h)
  · intro i j e
    exact False.elim (e rfl)
  intro x _
  funext i
  exact False.elim (List.not_mem_nil i.property)

theorem from_cabinet [NeZero n] (q : Verified x C (Recording.label τ) s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (e : s = tones n r)
    (t : Matched x (Recording.label τ) s)
    (h : Projection.Inverse x C (Recording.label τ) r D H T) :
    let a := tables n r D H x
    let y := keep a x
    Shot (rowBits n r) (Collect.extract (Roll.layer y)) (Observed.stack n y) (due n a) T := by
  subst s
  intro a y
  have g := recorded q z b rfl h
  have d : Actual.record (Uncut.thin y) = Collect.extract (Roll.layer y) :=
    Collect.Splitter.strip_extract (Roll.layer y)
  rw [Observed.stack,d]
  exact g.shot (t.same q z)

/-! The old-only compressed product receives bounded probes, a compact ribbon, and a valid postorder with empty active set. -/
section
open Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Phys.Reader.Collect.Balance

structure Callable (n r : ℕ) (y : Cabinet F) (R : Reduce.Peel.State F) : Prop where
  portrait : Portrait (Retie.lit n r) (Retie.job n R.1 R.2.2) []
  probes : Uses n (Retie.job n R.1 R.2.2).1 (Uncut.thin y).2
  range : Compressed.Bounded (Uncut.thin y).2 n (Roll.depth (Roll.layer y))

theorem callable [NeZero n] (w : Observed.Source n r y)
    (u : Shot (rowBits n r) (Collect.extract (Roll.layer y)) (Observed.stack n y) p T) :
    Callable n r y (Observed.stack n y) := by
  let R := Observed.stack n y
  have t : Reduce.Peel.Trace n (Collect.extract (Roll.layer y)) R.1 := u.trace
  have h₀ : Actual.record (Uncut.thin y) = Collect.extract (Roll.layer y) :=
    Collect.Splitter.strip_extract (Roll.layer y)
  have pad : Reduce.Peel.Padded n (Actual.record (Uncut.thin y)) := h₀.symm ▸ w.padding
  have v : Reduce.Peel.Padded n R.1 := pad.pack.finish _
  obtain ⟨β,P,A₀,M,μ,Q,l,a,k,_⟩ := u.book
  refine ⟨⟨?_,?_,v⟩,?_,?_⟩
  · refine ⟨false,β,Gauge.rawFee n R.2.2,p,P,A₀,zeroForm F n,[],?_⟩
    have e : sides (Retie.lit n r) (Retie.job n R.1 R.2.2) = tones n r :=
      congrArg signs (Retie.lit_bits n r)
    rw [show sides (Retie.lit n r) (Retie.job n (Observed.stack n y).1
      (Observed.stack n y).2.2) = _ from e]
    exact empty_job l a k
  · obtain ⟨s,xs,b,c,d⟩ := w.compact t
    exact ⟨s,xs,b,c,d⟩
  · obtain ⟨xs,b,g⟩ := w.usage t
    exact ⟨xs,b,g⟩
  intro i b
  let z := Roll.layer y
  let j : Fin z.1.1.1 := ⟨i,b.trans_eq w.rapid.size.symm⟩
  rw [Roll.depth,totalN]
  exact single_le_sum (f:=fun i : Fin z.1.1.1 => (z.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

end

/-! Undo the two-axis basis correction in the congruence and cancel its composition with the peeled primal product. -/
theorem two_sum (μ : Fin n → Fin n) (Q : Fin n → F × F)
    (C : Matrix (Fin n) (Fin n) F) :
    pairsAt μ C Q = Repair.transport (Gauge.byPair μ Q) C := by
  let V := Gauge.byPair μ Q
  have h (i) : Matrix.toLin' Vᵀ (axis F i) =
      (Q i).1 • axis F i + (Q i).2 • axis F (μ i) := by
    funext j
    exact dot_axis (Vᵀ j) i
  have z (i j) : (C *ᵥ axis F i) j = C j i := dot_axis (C j) i
  change _ = Repair.transport V C
  ext i j
  rw [← transport_change,Uncut.change,Matrix.of_apply,h,h]
  simp only [pairsAt,Matrix.of_apply,termTwo,add_dotProduct,smul_dotProduct,
    Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,
    axis_dot,z,smul_eq_mul]
  ring

theorem combine {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
    (k : E.toLinearMap = Gauge.relabel M G₀) (b : ∀ i, M (T i) = axis F i)
    (i j : Fin n) :
    E.symm (axis F i) ⬝ᵥ Repair.transport G₀ C *ᵥ E.symm (axis F j) =
      T i ⬝ᵥ C *ᵥ T j := by
  have l : Function.Surjective M := by
    intro x
    refine ⟨Matrix.toLin' G₀ᵀ (E.symm x),?_⟩
    change Gauge.relabel M G₀ (E.symm x) = x
    rw [← k]
    exact E.apply_symm_apply _
  have e (i) : Matrix.toLin' G₀ᵀ (E.symm (axis F i)) = T i := by
    apply LinearMap.injective_iff_surjective.mpr l
    rw [b]
    change Gauge.relabel M G₀ (E.symm (axis F i)) = axis F i
    rw [← k]
    exact E.apply_symm_apply _
  rw [← transport_change,Uncut.apply_change,e,e]

/-! The two-sided product recovers the exposed contact on every true row. Test membership in a hidden block with two owner probes. -/
section
open Replace.Passage

def images (n r : ℕ) (R : Reduce.Peel.State F) :=
  (Postorder.Split.Pages.Compressed.short (Retie.lit n r) (Retie.job n R.1 R.2.2)).1

def feed (n r : ℕ) (R : Reduce.Peel.State F) (b : Flip.Board F) : Feed F :=
  ((Replace.factor true (images n r R),Reduce.Peel.output b R.2.1),enumerate b.2.1 b.1)

theorem Shot.raw [NeZero n] (w : Shot (rowBits n r) κ R p T)
    (h : Callable n r y R) (t : Flip.Encodes board C (rowBits n r))
    (i j : Fin n) (m : rowBits n r i = true) :
    rowsOut (feed n r R board) i.val j.val = T i ⬝ᵥ C *ᵥ T j := by
  obtain ⟨β,P,A₀,M,μ,Q,l,a,k,g,u,c,b⟩ := w.book
  obtain ⟨B,d,v⟩ := h.portrait.primal (empty_job l a k)
  have z : Replace.Press n (Replace.factor true (images n r R)) B.symm :=
    v.press (NeZero.pos n) true
  have f := g.result t (two_sum ..) (transport_alt _ t.alt) u
  have o : Lists board.2.1 n (enumerate board.2.1 board.1) := by
    rw [t.size];exact enumerate_spec _ _
  exact (Replace.Passage.out z f j o ((t.color i).trans m)).trans
    (combine (d.trans c) b i j)

def masked (a : Tables) (i j : ℕ) :=
  inVirtual a i && inVirtual a j && decide (owners a i = owners a j)

theorem mask_exact (q : Verified x C root s) (z : r ≤ n)
    (fix : ∀ i, root (root i) = root i) (D H : ℕ) (i j : Fin n) :
    let a := tables n r D H x
    masked a i.val j.val = true ↔
      inVirtual a i.val = true ∧ Projection.joined root a i = Projection.joined root a j := by
  simp only [masked,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,r⟩,e⟩
    obtain ⟨j₀,d,c,v⟩ := (in_virtual q z).mp l
    obtain ⟨k,e₀,b,w⟩ := (in_virtual q z).mp r
    refine ⟨l,?_⟩
    rw [Projection.gather q z c v,Projection.gather q z b w]
    exact Fin.ext (((q.member_data c.1 v _ _).2.1.symm.trans e).trans
      (q.member_data b.1 w _ _).2.1)
  rintro ⟨l,e⟩
  obtain ⟨k,d,c,v⟩ := (in_virtual q z).mp l
  have g := (Projection.fibre q z fix c).mp (e.symm.trans (Projection.gather q z c v))
  exact ⟨⟨l,(in_virtual q z).mpr ⟨k,d,c,g⟩⟩,((q.member_data c.1 v _ _).2.1).trans
    (q.member_data c.1 g _ _).2.1.symm⟩

/-! D.1. One fixed projection program, correct for every inverse witnessing the frozen system. -/
def published (a : Tables) (z : Feed F) : Flip.Board F :=
  let g := rowsOut z
  let h := rectangle z.2.1 z.1.2.1 (fun k j =>
    if masked a (z.2.2 k) j then 0 else g (z.2.2 k) j)
  (z.1.2.1,z.1.2.2.1,Flip.writeRows z.2.2 h z.2.1)

theorem reading (a : Tables) (n r : ℕ) (R : Reduce.Peel.State F)
    (b : Flip.Board F) (i j : ℕ) (u : i < b.1) (v : j < b.1)
    (w : b.2.1 i = true) :
    (published a (feed n r R b)).2.2 i j =
      if masked a i j then 0 else rowsOut (feed n r R b) i j := by
  have y := enumerate_spec b.2.1 b.1
  obtain ⟨k,m,z⟩ := y.all i u w
  let h := rectangle (enumerate b.2.1 b.1).1 b.1 (fun k j =>
    if masked a ((enumerate b.2.1 b.1).2 k) j then 0
      else rowsOut (feed n r R b) ((enumerate b.2.1 b.1).2 k) j)
  have t := Flip.writes h y.inject k m
  rw [z] at t
  exact (congrFun t j).trans ((rectangle_in _ m v).trans (by rw [z]))

def packed (x : Cabinet F) (a : Tables) := Observed.stack x.1.1.1.1.1.1 (keep a x)
def supply (x : Cabinet F) (a : Tables) (b : Flip.Board F) :=
  feed x.1.1.1.1.1.1 x.1.1.1.1.1.2 (packed x a) b

def project (x : Cabinet F) (a : Tables) (b : Flip.Board F) := published a (supply x a b)

theorem project_eq (b : x.1.1.1.1.1 = (n,r)) (a : Tables) (w : Flip.Board F) :
    project x a w = published a (feed n r (Observed.stack n (keep a x)) w) := by
  simp only [project,supply,packed,b]

theorem correct [NeZero n] (q : Verified x C (Recording.label τ) s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (e : s = tones n r) (t : Matched x (Recording.label τ) s)
    (w : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val))
    (l : Flip.Encodes board C (rowBits n r))
    (h : Projection.Inverse x C (Recording.label τ) r D H T) :
    let a := tables n r D H x
    Flip.Encodes (project x a board) (Projection.exposed C (Recording.label τ) a T)
      (rowBits n r) := by
  intro a
  have g := from_cabinet q z b e t h
  have y := callable (source q z b e D H w) g
  have fixed : ∀ i, Recording.label τ (Recording.label τ i) = Recording.label τ i := by
    intro i; simp [Recording.label]
  rw [project_eq b]
  refine Projection.encode q z fixed h e.symm l.alt l.graded l.size l.color ?_
  intro i j m
  rw [reading _ _ _ _ _ _ _ (i.isLt.trans_eq l.size.symm) (j.isLt.trans_eq l.size.symm)
    ((l.color i).trans m),g.raw y l i j m]
  simp only [Projection.exposed,a,mask_exact q z fixed]

end

end

end Hidden

end NR53.Branched.Rescan.Period
