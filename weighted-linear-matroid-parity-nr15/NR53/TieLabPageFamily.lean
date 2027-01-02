import NR53.TieLabMark
import NR53.ThinRunInput
import NR53.RefillForest
import NR53.TraceWalk
import NR53.RestartDepot

/-! Price legality of the terminal alternating correction for the actual physical sides. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

theorem cross_sum {i₀ j₀ : Fin n} {x y : Fin n → F} {c : Fin n → Bool}
    (g : ∀ i j, x i ≠ 0 → y j ≠ 0 → c i ≠ c j)
    (v : biv x y i₀ j₀ ≠ 0) : c i₀ ≠ c j₀ := by
  intro e
  apply v
  have a : x i₀ * y j₀ = 0 := by
    by_contra h;exact g _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) e
  have b : y i₀ * x j₀ = 0 := by
    by_contra h;exact g _ _ (right_ne_zero_of_mul h) (left_ne_zero_of_mul h) e.symm
  rw [biv,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,a,b,sub_zero]

theorem Exit.legal (r₀ : Exit s P d K f color z z' J root W N G)
    (h : Joined s P d times color f K) :
    Legal (evalAt n z'.1.1.1.2) (Front.paint n z'.1.1)
      (matrixForm (biv_alt (G *ᵥ center s f) (G *ᵥ lateRow s d K))) := by
  have a : ∀ i j, (G *ᵥ center s f) i ≠ 0 → (G *ᵥ lateRow s d K) j ≠ 0 →
      shade n z' i ≠ shade n z' j := by
    intro i j g l e
    obtain ⟨i',r,y⟩ := vec_trace g
    obtain ⟨j',u,v⟩ := vec_trace l
    rw [r₀.colors i i' r,r₀.colors j j' u] at e
    exact (h.beta v).1 (e.symm.trans (h.column y).1)
  intro i j v
  rw [matrix_at] at v
  refine ⟨r₀.safe i j v,?_⟩
  have b := cross_sum a v
  change (if shade n z' i then (1:ℤ) else -1) + (if shade n z' j then 1 else -1) = 0
  cases u : shade n z' i <;> cases o : shade n z' j <;> simp [u,o] at b ⊢

/-! After removal of the temporary source, apply the terminal correction once and retain exactly the numerical postorder instructions. -/
set_option maxHeartbeats 1100000 in
theorem Exit.restored (r₀ : Exit s P d K f color z z' J root W N G)
    (h : Joined s P d times color f K) (b : Binary root)
    (t : ∀ i, TrueDepth (piles n z' i))
    (same : ∀ i j, root i = root j → Front.paint n z'.1.1 i = Front.paint n z'.1.1 j) :
    ∃ β, Footprint false (Collect.extract (Roll.layer (Uncut.thin z'))) β root
      (leafPrice n z') (evalAt n z'.1.1.1.2) (Front.paint n z'.1.1)
      (Uncut.change K W) (transport G K) N := by
  obtain ⟨_,_,i,j,B,A,P₀,a,_,m⟩ := r₀.reached
  obtain ⟨β,p⟩ := footprints a b m t
  have e := p.correct paint_odd same (biv_alt (G *ᵥ center s f) (G *ᵥ lateRow s d K)) (r₀.legal h)
  rw [p.chart] at e
  have g : ∀ (C D : Matrix (Fin n) (Fin n) F),
      Uncut.change C N + Uncut.change D N = Uncut.change (C+D) N := by
    intro C D
    ext i j
    simp only [Uncut.change,Matrix.add_apply,Matrix.of_apply,Matrix.add_mulVec,dotProduct_add]
  rw [g,show transport G (adjusted s d K f) +
      biv (G *ᵥ center s f) (G *ᵥ lateRow s d K) = transport G K from repaired_exact G K s d f,
    r₀.full.change] at e
  have c : Collect.extract (Roll.layer (Uncut.thin z')) = Collect.extract (Roll.layer z') :=
    Collect.Splitter.strip_extract (Roll.layer z')
  rw [c]
  exact ⟨β,e⟩

def chainMap (s : Fin n) (f : V → Fin n → F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  (Matrix.toLin' (changeAt s (summed f))ᵀ).comp W

theorem Exit.link (r₀ : Exit s P d K f color z z' J root W N G) :
    Pulls (exiting G s f) N (chainMap s f W) :=
  r₀.full.comp (D:=changeAt s (summed f)) (fun _ => rfl)

/-! One same-pivot chain with all physical pairs present. The starting toll of every leaf is preserved and every original axis is transported by the same certified matrix. -/
section
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}

def Tolls (τ : Reprice.Task X n) (π : Fin n → ℤ) :=
  ∀ k, π (τ.fst k) + π (τ.snd k) = τ.toll k

def Twins (root : Fin n → Fin n) (σ : Fin n → ℤ) :=
  ∀ i j, root i = root j → σ i = σ j

structure Restored (τ : Reprice.Task X n) (s : Fin n) (P d : Fin n → ℤ)
    (K : Matrix (Fin n) (Fin n) F) (f : V → Fin n → F) (color : Fin n → Bool)
    (z y : Cabinet F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  same : Front.paint n y.1.1 = Front.paint n z.1.1
  toll : Tolls τ (leafPrice n y)
  charge : ∀ i : Fin n, Spent i z y ((leftTime z:ℤ)-d i)
  issued : ∃ β G N,
    Footprint false (Collect.extract (Roll.layer y)) β (Recording.label τ)
      (leafPrice n y) (evalAt n y.1.1.1.2) (Front.paint n y.1.1)
      (Uncut.change K W) (transport G K) N ∧
    Pulls (exiting G s f) N (chainMap s f W) ∧
    IsUnit (exiting G s f) ∧ Preserves (exiting G s f) color (shade n y) ∧
    Carries (outerPrices s P d (leftTime z)) (evalAt n y.1.1.1.2) (exiting G s f)

set_option maxHeartbeats 1100000 in
theorem outlet (w : Walk A z P₀ z') (a : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K)
    (q : Uncut J (Recording.label τ) (piles n z) (Wedge.home A) B.B
      (transport D (adjusted s d K f)) M)
    (u : Pulls D M W) (v : Preserves D color (shade n z))
    (t : ∀ i, TrueDepth (piles n z i)) (cost : Tolls τ (leafPrice n z))
    (same : Twins (Recording.label τ) (Front.paint n z.1.1)) :
    Restored τ s P d K f color z (Uncut.thin z') W := by
  have r : History τ J (Front.paint n z.1.1) z univ := by
    refine ⟨?_,t,rfl,fun i _ => cost i⟩
    rw [(Phys.printed a.ready.root.data).1,(Phys.printed a.ready.root.data).2]
    exact ⟨_,q.chart⟩
  have y := r.advance w
  obtain ⟨G,N,e⟩ := arrive a h w q u v
  obtain ⟨β,c⟩ := e.restored h (Reader.binary τ) y.depth (by rw [y.paint]; exact same)
  exact ⟨y.paint,fun i => y.fee i (mem_univ i),e.charge,β,G,N,c,e.link,e.unit,e.sides,e.carries⟩

end

/-! Recovering original leaf labels before a new local search. The choice of first leg need not agree with a previous traversal. -/
section
open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}

def PairId (τ : Reprice.Task X n) (j i : Fin n) : Prop :=
  ∃ k, j = τ.snd k ∧ i = τ.fst k

theorem original_pair {i j : Fin n} (u : i ≠ j) (b : Recording.label τ j = Recording.label τ i) :
    PairId τ j i ∨ PairId τ i j := by
  have t : τ.name j = τ.name i := by
    simpa only [Recording.label,Reprice.Task.right] using congrArg τ.name b
  rcases τ.pairs j t with v|v <;> rcases τ.pairs i rfl with a|a
  · exact (u (a.trans v.symm)).elim
  · exact .inr ⟨_,a,v⟩
  · exact .inl ⟨_,v,a⟩
  exact (u (a.trans v.symm)).elim

theorem paired (h : Built r β π p σ T A₀) (v : respects (Recording.label τ) β) :
    β.Pairs (fun j i => PairId τ j i ∨ PairId τ i j) := by
  induction h with
  | void => trivial
  | pair ne _ _ => exact original_pair ne v
  | merge _ _ _ k m => exact ⟨k v.1,m v.2⟩
  | raise _ _ _ _ _ _ _ _ _ k => exact k v
  | adjust _ _ _ k => exact k v

theorem named (e : β.Pairs (PairId τ)) :
    β.Pairs (fun j i => Recording.label τ j = j ∧ Recording.label τ i = j) := by
  induction β with
  | void => trivial
  | pair j i =>
    obtain ⟨k,rfl,rfl⟩ := (show PairId τ j i from e)
    simp [Spin.Structure.Pairs,Recording.label]
  | merge _ _ k m => exact ⟨k e.1,m e.2⟩
  | stretchBy _ _ k => exact k e

theorem fee_parity (e : β.Pairs (PairId τ)) (c : Tolls τ π) : β.EvenFees π := by
  apply e.even
  rintro j i ⟨k,rfl,rfl⟩
  rw [c k,τ.even]

/-! Logical tables for the postorder scan. Their entries are used only to prove that the abbreviated pile data have a legal realization. -/
def page (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F)
    (bks : Mem (Grid F)) : Refill.File F :=
  (((a,((n,fun _ => false,fun _ _ => 0),fees),κ),bks),labels)

def memo (n a : ℕ) (κ : Replace.Packet F) (H : Form F (Fin n → F)) : Mem (Grid F) :=
  fun o i j =>
    if hi : i < n then
      if hj : j < n then
        if j < a then 0 else
          let b := Branched.orderTag n κ
          if b.Seen o ⟨i,hi⟩ ⟨j,hj⟩ then 0 else
            (b.motion H o).val (axis F ⟨i,hi⟩) (axis F ⟨j,hj⟩)
      else 0
    else 0

theorem read_memo {o : ℕ} {V : Set (Fin n)} {H₁ : Form F (Fin n → F)}
    (v : (Branched.orderTag n κ).Readout ((Branched.orderTag n κ).motion H₀) o V H₁) :
    StoredAt n a (memo n a κ H₀) o V H₁ := by
  intro i h _ j u
  simp only [memo,i.isLt,j.isLt,dite_eq_left,Fin.eta]
  rw [v i h j u]

theorem open_memo (k : Kept (Branched.orderTag n κ).Known r 0 β π p σ T A₀)
    (num : κ.1 = β.nodes) (blank : Blank β H₀) :
    Orders (page n a labels fees κ (memo n a κ (forestForm H₀ A₀))) r 0 β π p σ T A₀ :=
  (k.routes num blank).1.map (fun _ _ _ _ _ h => read_memo h)

set_option maxHeartbeats 700000 in
theorem read_page (k : Kept (Branched.orderTag n κ).Known r 0 β π p (tones n a) T A₀)
    (num : κ.1 = β.nodes) (blank : Blank β H₀)
    (pairs : respects (Recording.label τ) β) (cost : Tolls τ π)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val) (base : ∀ i, π i = fees i.val) :
    ∃ γ T' g G₀, Equivalent β γ ∧
      Tops (page n a labels fees κ (memo n a κ (forestForm H₀ A₀)))
        (physical (forestForm H₀ A₀)) (Recording.label τ) π p κ.1 γ A₀ T' g G₀ := by
  obtain ⟨γ,T',e,t,q,_⟩ := (open_memo (a:=a) (labels:=labels) (fees:=fees) k num blank).orient
    (paired k.taped.built pairs) (sign_odd _)
  obtain ⟨g,G₀,u⟩ := Refill.complete q (Reader.binary τ) lab (named t) (fee_parity t cost)
    (fun i _ => base i) (fun _ _ => rfl) (num.trans e.nodes.symm) (e.blank blank)
  exact ⟨_,_,_,_,e,u⟩

/-! A complete local postorder scan, with logical contact matrices obtained by replaying the proof of the stored operators. -/
structure PageProof (y : Refill.File F) (τ : Reprice.Task X n) (r : Bool)
    (β : Spin.Structure (Fin n)) (T : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (H₀ : Form F (Fin n → F))
    (J C : Matrix (Fin n) (Fin n) F) (π p : Fin n → ℤ) (g : Fin n → Fin n)
    (G₀ : Fin n → FamilyOut F (Fin n)) : Prop where
  size : y.width = n
  rows : y.rows ≤ n
  full : β.zone = Set.univ
  tree : Built r β π p (tones n y.rows) T A₀
  blank : Blank β H₀
  legal : Legal p (tones n y.rows) H₀
  table : StoredAt n y.rows y.blocks y.count Set.univ H₀
  raw : physical (forestForm H₀ A₀) = J
  chart : J = Uncut.change C (mat A₀)
  parts : ∃ γ Q₀, Equivalent β γ ∧
    Tops y J (Recording.label τ) π p y.count γ A₀ Q₀ g G₀

/-! The local file recovers every physical axis map. Subtree representatives need only realize the partition of the postorder record. -/
namespace PageProof
variable (v : PageProof y τ r β T A₀ H₀ J C π p g G₀)

include v

theorem fixed (i : Fin n) : g (g i) = g i := by
  obtain ⟨γ,_,e,k⟩ := v.parts
  exact (k.split.inside _ (by rw [e.zone,v.full];trivial : i ∈ γ.zone)).2

theorem same (i j : Fin n) : g i = g j ↔ β.together i j := by
  obtain ⟨γ,_,e,k⟩ := v.parts
  have a (i : Fin n) : i ∈ γ.zone := by rw [e.zone,v.full];trivial
  exact (k.split.same i (a i) j (a j)).trans (e.same _ _)

theorem partAt {k : Fin n} (m : g k = k) :
    Refill.Branch y J (Recording.label τ) π p y.count A₀ k (Reader.part g k) (G₀ k) := by
  obtain ⟨γ,_,e,f⟩ := v.parts
  exact f.part _ ⟨by rw [e.zone,v.full];trivial,m⟩

theorem past (i : Fin n) : TrueDepth (y.pile n y.count i) ∧
    π i = originalPrice i (g i) (p i) (y.pile n y.count i) :=
  (v.partAt (v.fixed i)).past i rfl

theorem uncut : Uncut J (Recording.label τ) (y.pile n y.count) g
    (physical H₀) C (mat A₀) := by
  have d (i) : i ∈ β.zone := by rw [v.full];trivial
  refine ⟨⟨v.fixed,fun _ w => (v.partAt w).tree,?_⟩,
    (mat_bij v.tree.operator (vac_ne v.tree.confined.one)).1,?_⟩
  · intro i j n
    rw [← v.raw]
    exact Refill.cross_read v.tree (d i) (d j) (mt (v.same i j).mpr n) _
  intro i j
  rw [v.chart]
  rfl

theorem line (i : Fin n) : y.line i.val = y.cell i.val y.count :=
  tab_in _ _ (i.isLt.trans_eq v.size.symm)

theorem head (i : Fin n) : y.heads i.val = (g i).val := by
  rw [Refill.File.heads,tab_in _ _ (i.isLt.trans_eq v.size.symm),v.line]
  exact ((v.partAt (v.fixed i)).live i rfl).head

theorem fee (i : Fin n) : y.fees i.val = p i := by
  rw [Refill.File.fees,tab_in _ _ (i.isLt.trans_eq v.size.symm),v.line]
  exact ((v.partAt (v.fixed i)).live i rfl).price

theorem tower (i : Fin n) : y.towers i.val = y.pile n y.count i := by
  rw [Refill.File.towers,tab_in _ _ (i.isLt.trans_eq v.size.symm),v.line]
  rfl

end PageProof

/-! Supply a source of either color at a specified price, leaving the assembled stacks unmodified. -/
section
open Restart

def localFamily (H₀ : Form F (Fin n → F)) (g : Fin n → Fin n) (x : Fin n → F) :
    Family F (Fin n) (Tips g) where
  B := physical H₀
  c := x
  J i := biv (axis F i.val) (axis F (g i.val))
  form := H₀.table_alt _
  dir _ := ⟨_,_,rfl⟩

def localInput (y : Refill.File F) (c : Mem F) (α : ℤ) (L : ℕ) : Cabinet F :=
  ((((Restart.board y c,y.fees),-α,L,fun _ => 0),0,fun _ _ => 0),y.towers)

namespace PageProof
variable (v : PageProof y τ r β T A₀ H₀ J C π p g G₀)

def hubs (v : PageProof y τ r β T A₀ H₀ J C π p g G₀) (x : Fin n → F) :
    Hubs (localFamily H₀ g x) (Main g) where
  ofAxis i := ⟨g i,v.fixed _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : g i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,e,h⟩ := (v.partAt i.property).shelf.other
    exact ⟨⟨k,fun a => h (a.symm.trans e)⟩,Subtype.ext e⟩
  direction _ := rfl

include v

theorem hub_part (k : Main g) : {i | (v.hubs x).ofAxis i = k} = Reader.part g k.val := by
  ext i
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem loaded :
    Loaded (v.hubs x) (tones n y.rows) p (y.pile n y.count) (outputs g G₀) := by
  intro k
  rw [v.hub_part k]
  exact (v.partAt k.property).shelf

variable {c : Mem F} {L : ℕ}

theorem input (b : ∀ i : Fin n, c i.val = x i) (d : ∃ q, MonoRow (rowBits n y.rows) q x) :
    InputOK (v.hubs x) (Restart.board y c) := by
  refine ⟨v.size,v.rows,v.head,fun _ _ => v.table.get v.legal (y:=Restart.board y c) rfl rfl
    (Set.mem_univ _) (Set.mem_univ _),b,?_,?_⟩
  · rw [Restart.side_eq]
    intro i j h
    have e := (v.legal i j h).2
    change rowBits n y.rows j = !(rowBits n y.rows i)
    cases u : rowBits n y.rows i <;> cases w : rowBits n y.rows j <;>
      simp [tones,Branched.signs,u,w] at e ⊢
  rw [Restart.side_eq]
  exact d

theorem stacked (b : ∀ i : Fin n, c i.val = x i) (d : ∃ q, MonoRow (rowBits n y.rows) q x)
    (e : Above p x α) :
    Stacked (v.hubs x) (localInput y c α L) (outputs g G₀) := by
  refine ⟨⟨v.input b d,?_,?_,?_⟩,?_,?_⟩
  · intro i j t
    change 0 ≤ y.fees i.val + y.fees j.val
    rw [v.fee,v.fee]
    exact (v.legal i j t).1
  · intro i t
    change 0 ≤ -α + y.fees i.val
    rw [v.fee]
    have h : α ≤ p i := e i t
    omega
  · intro i
    change tint (y.fees (g i).val) = tint (y.fees i.val)
    rw [v.fee,v.fee]
    apply Fin.ext
    change (p (g i) % 2).toNat = (p i % 2).toNat
    rw [(v.partAt (v.fixed i)).tint i rfl]
  · exact fun i j t => v.blank i j ((v.same i j).mp (congrArg Subtype.val t))
  change Loaded _ (Branched.signs (side (small n y.rows))) (evalAt n y.fees) (piles n _) _
  rw [Restart.side_eq,show evalAt n y.fees = p from funext v.fee,
    show piles n (localInput y c α L) = y.pile n y.count from funext v.tower]
  exact v.loaded

end PageProof

end

end

end NR53.Repair.Actual
