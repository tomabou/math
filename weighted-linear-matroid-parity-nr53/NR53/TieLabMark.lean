import NR53.RepairChildren
import NR53.UncutApply
import NR53.TieLabCorrect
import NR53.TieLabIssued

/-! R.2. The numerical transfer matrix acts on contact columns, dual to the change of exposed axes in the physical view. -/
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

def Pulls (D : Matrix (Fin n) (Fin n) F) (M N : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  ∀ v, Dᵀ *ᵥ M v = N v

theorem Pulls.comp (c : Pulls G W M) (r : Pulls D M N) :
    Pulls (G * D) W N := by
  intro v
  rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,c,r]

theorem Pulls.ident (M : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Pulls (1 : Matrix (Fin n) (Fin n) F) M M := by
  intro v; simp

theorem Pulls.change (c : Pulls D M N) (K : Matrix (Fin n) (Fin n) F) :
    Uncut.change (transport D K) M = Uncut.change K N := by
  ext i j
  rw [Uncut.change,Uncut.change,Matrix.of_apply,Matrix.of_apply,
    transport,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_mulVec,← Matrix.mulVec_transpose,c,c]

theorem transport_change (D K : Matrix (Fin n) (Fin n) F) :
    Uncut.change K (Matrix.toLin' Dᵀ) = transport D K := by
  ext i j
  have h (a) : Matrix.toLin' Dᵀ (axis F a) = D a := by
    ext b
    rw [Matrix.toLin'_apply]
    exact dot_axis _ _
  rw [Uncut.change,Matrix.of_apply,h,h]
  exact dotProduct_mulVec _ _ _

/-! The two actual transformations at a stop. Opening a part undoes the recorded shear even when internal entries are masked in the visible table. -/
section
variable {o : H → Prop} {p s₀ : Fin n → ℤ} {h : Fin n → Pile F}

theorem open_pile (a : Peel A s₀ p h P₀ o)
    (q : Uncut J root h (Wedge.home A) B.B C M) (u : NoInside A B.B) :
    ∃ N, Uncut J root a.pile (Wedge.home a.hubs) a.mat
      (transport (unfoldRows A a.coeff) C) N ∧ Pulls (unfoldRows A a.coeff) N M := by
  obtain ⟨v,r,b⟩ := Released.full_view a q.chart u
  have y : (fun i => colsMap v (axis F i)) = v := funext (colsMap_axis v)
  have l : a.L.comp (colsMap v) = M := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change a.L (colsMap v (axis F i)) = _
    rw [colsMap_axis,← b i]; rfl
  have e : Pulls (unfoldRows A a.coeff) (colsMap v) M := fun i => LinearMap.congr_fun l i
  refine ⟨colsMap v,⟨?_,?_,?_⟩,e⟩
  · rw [y];exact r
  · intro x y g;apply q.inject;rw [← l];exact congrArg a.L g
  · intro i k
    exact (q.all _ _).trans (congrFun (congrFun (e.change C).symm i) k)

theorem event (w : Look A z P₀)
    (q : Uncut J root (piles n z) (Wedge.home A) B.B C M) :
    ∃ N, Uncut J root (piles n (hopBack z)) (Wedge.home w.peel.hubs)
      w.peel.family.B (transport (TickMatrix w) C) N ∧ Pulls (TickMatrix w) N M := by
  have b : Uncut J root w.stored (Wedge.home w.parts) (w.guide.outside B.B)
      (Uncut.rotate w.guide C) (w.guide.forward.comp M) :=
    q.shift w.guide B.form z.1.1.1.1 w.state.root.data.mat (elapsed z)
  have v : Pulls (slide w.guide) (w.guide.forward.comp M) M :=
    fun i => Uncut.left w.guide (M i)
  have y : Uncut.rotate w.guide C = transport (slide w.guide) C := transport_change _ _
  rw [y] at b
  obtain ⟨N,a,c⟩ := open_pile w.peel b (w.guide.clean B.form B.c)
  rw [transport_comp] at a
  rw [StepView.newpile w]
  exact ⟨N,a,c.comp v⟩

end

/-! The transported columns have the same physical row or column type, including across simultaneous releases. -/
theorem side_shade (z : Cabinet F) {i j : Fin n}
    (e : Front.paint n z.1.1 i = Front.paint n z.1.1 j) :
    shade n z i = shade n z j := by
  change (if shade n z i then (1:ℤ) else -1) = (if shade n z j then 1 else -1) at e
  cases h : shade n z i <;> cases g : shade n z j <;> simp_all

theorem tick_side (w : Look A z P₀) (v : Preserves D color (shade n z)) :
    Preserves (TickMatrix w * D) color (shade n (hopBack z)) := by
  intro i j h
  obtain ⟨k,a,c⟩ := mul_trace h
  obtain ⟨l,g,y⟩ := mul_trace a
  have r : shade n z l = shade n z k := by
    rcases slide_cases w.guide y with rfl | ⟨b,rfl,_⟩
    · rfl
    exact (side_shade z (Save.homogeneous w.guide B.form w.state.root.priced
      w.state.root.one_color l b).2).symm
  have u : shade n z i = shade n z l := by
    rcases unfold_cases g with rfl|⟨b,rfl⟩
    · rfl
    exact (side_shade z (w.peel.shear.same i b).2).symm
  exact u.trans (r.trans (v _ _ c))

theorem pivot_side (h : Joined s P d times color f K)
    (g : Preserves G color (shade n z)) : Preserves (exiting G s f) color (shade n z) := by
  intro i j v
  unfold exiting at v
  by_cases e : j = s
  · subst j;rw [pivot_column] at v
    obtain ⟨k,a,b⟩ := vec_trace v
    exact (g i k a).trans (h.column b).1
  rw [unchanged_column _ _ e] at v
  exact g i j v

/-! Movement endpoint with the full physical chart. A single accumulated matrix accounts for both the price inequalities and the new chart. -/
def Reached (J : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (z : Cabinet F)
    (C : Matrix (Fin n) (Fin n) F) (x : Fin n → F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (B : Family F (Fin n) U) (A : Hubs B H)
    (P₀ : H → FamilyOut F (Fin n)), Stacked A z P₀ ∧ B.c = x ∧
      Uncut J root (piles n z) (Wedge.home A) B.B C M

theorem travel (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x)
    (q : Uncut J root (piles n z) (Wedge.home A) B.B (transport D K) M)
    (u : Pulls D M W) (v : Preserves D color (shade n z)) :
    ∃ G N, Passage d P α K x (t+leftTime z) (evalAt n z'.1.1.1.2) G ∧
      Above (evalAt n z'.1.1.1.2) (G *ᵥ x) (α+(t+leftTime z)) ∧
      Pulls G N W ∧ Preserves G color (shade n z') ∧
      Reached J root z' (transport G K) (G *ᵥ x) N := by
  induction j generalizing t D M with
  | stop a e =>
    rw [e,Nat.cast_zero,add_zero]
    exact ⟨D,M,r.route,r.above a,u,v,_,_,inferInstance,inferInstance,_,_,_,a,r.source,q⟩
  | @step U H _ B A z y P₀ w _ ih =>
    obtain ⟨L,q',u'⟩ := event w q
    rw [transport_comp] at q'
    have e : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    rw [← e]
    exact ih (r.step h m w) q' (u'.comp u) (tick_side w v)

/-! Interface of a same-pivot repair. The returned basis maps act on every external column, not only on the internally tested source. -/
structure Exit (s : Fin n) (P d : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F)
    (f : V → Fin n → F) (color : Fin n → Bool) (z z' : Cabinet F)
    (J : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (W N : (Fin n → F) →ₗ[F] (Fin n → F)) (G : Matrix (Fin n) (Fin n) F) : Prop where
  reached : Reached J root z' (transport G (adjusted s d K f)) (G *ᵥ center s f) N
  full : Pulls G N W
  invertible : IsUnit G
  colors : Preserves G color (shade n z')
  carries : Carries (outerPrices s P d (leftTime z)) (evalAt n z'.1.1.1.2) (exiting G s f)
  unit : IsUnit (exiting G s f)
  sides : Preserves (exiting G s f) color (shade n z')
  charge : ∀ i : Fin n, Spent i z z' ((leftTime z:ℤ)-d i)
  safe : Safe (evalAt n z'.1.1.1.2) (biv (G *ᵥ center s f) (G *ᵥ lateRow s d K))

theorem arrive (a : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K) (j : Walk A z P₀ z')
    (q : Uncut J root (piles n z) (Wedge.home A) B.B (transport D (adjusted s d K f)) M)
    (u : Pulls D M W) (v : Preserves D color (shade n z)) :
    ∃ G N, Exit s P d K f color z z' J root W N G := by
  obtain ⟨G,N,e,b,c,y,l⟩ := travel j a.frame h.separated h.initial q u v
  rw [zero_add] at e b
  obtain ⟨k,r⟩ := e.control h.separated h.initial
  obtain ⟨m,n,p,_⟩ := h.outlet k a.limit b r
  exact ⟨G,N,l,c,r,y,n,m,pivot_side h y,a.spent h j,p⟩

/-! A postorder record tied to the full unmasked table and its underlying physical coordinates. The matrix on raw axes can be read from either description. -/
section
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

structure Footprint (r : Bool) (κ : Replace.Packet F) (β : Spin.Structure (Fin n))
    (root : Fin n → Fin n) (π p σ : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  full : β.zone = Set.univ
  pairs : respects root β
  size : κ.1 = β.nodes
  chart : J = Uncut.change C M
  saved : ∃ (T : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
      (H₀ : Form F (Fin n → F)),
    Kept (Branched.orderTag n κ).Known r 0 β π p σ T A₀ ∧
    mat A₀ = M ∧ Legal p σ H₀ ∧
    (∀ i j, β.together i j → H₀.val (axis F i) (axis F j) = 0) ∧
    (∀ i j, ¬β.together i j → H₀.val (axis F i) (axis F j) = C i j) ∧
    physical (forestForm H₀ A₀) = J

theorem Footprint.correct (a : Footprint r κ β root π p σ J C M)
    (odd : ∀ i, σ i % 2 = 1) (same : ∀ i j, root i = root j → σ i = σ j)
    (v : Alt D) (y : Legal p σ (matrixForm v)) :
    Footprint r κ β root π p σ (J + Uncut.change D M) (C+D) M := by
  obtain ⟨T,A₀,H₀,h,g,l,_,b,x⟩ := a.saved
  have i := a.pairs.charge (s:=σ) (fun i _ j _ => same i j)
  obtain ⟨T',A₁,h',m',e⟩ := Remedy.adjust (check:=(Branched.orderTag n κ).Known)
    Remedy.known h odd i (l.plus y)
  refine ⟨a.full,a.pairs,a.size,?_,T',A₁,_,h',m'.trans g,
    outer_legal _ (l.plus y),out_zero _ _,?_,?_⟩
  · rw [a.chart]
    ext i j
    simp only [Uncut.change,Matrix.add_apply,Matrix.of_apply,Matrix.add_mulVec,dotProduct_add]
  · intro i j v'
    rw [outer_at,ite_eq_left v']
    change H₀.val _ _ + (matrixForm v).val _ _ = _
    rw [b _ _ v',matrix_at];rfl
  · rw [e,Remedy.plus h.clean.built,g,← x]
    rfl

/-! Recovering the complete change of axes from a physical stack with no external singletons. -/
section
open Phys.Reader.Collect Roll

set_option maxHeartbeats 1000000 in
theorem footprints (a : Stacked A z P₀) (b : Binary root)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i)) :
    ∃ β, Footprint false (Collect.extract (Roll.layer z)) β root (leafPrice n z)
      (evalAt n z.1.1.1.2) (Front.paint n z.1.1) J C M := by
  let p := evalAt n z.1.1.1.2
  let s := Front.paint n z.1.1
  let h := piles n z
  let f := Wedge.home A
  let Y := centers f Set.univ
  let T := fun k => P₀ (A.ofAxis k)
  have g : currentPin n z = f := (Phys.printed a.root.data).1
  have atHome (i) : f i ∈ Y := ⟨trivial,m.chart.fixed i⟩
  have q : Covers (Roll.layer z) f p h Y := by
    refine ⟨a.root.data.length,fun i _ => a.root.data.hub i,
      fun _ _ => rfl,fun _ _ => Pile.Same.refl _,fun i e => (e (atHome i)).elim⟩
  have shelves (k) (u : k ∈ Y) : Shelf s p h k (part f k) (T k) := by
    rw [segment _ u.2]
    have r := a.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from u.2] at r
    exact r
  have past (k) (_ : k ∈ Y) : Past h (leafPrice n z) p k (part f k) := by
    intro i hi
    rw [leafPrice,g,startPrices,show f i = k from hi]
    exact ⟨t _,rfl⟩
  obtain ⟨j,_⟩ := ByOwner.records (b₀:=Collect.start (Roll.layer z)) b (s:=s) paint_odd q shelves
    (fun k u => m.chart.trees k u.2) past (Nat.lt_succ_self _)
  have y : f ⁻¹' Y = Set.univ := Set.ext fun i => iff_true_intro (atHome i)
  rw [y] at j
  obtain ⟨_,β,P,A₀,len,zone,d,e,l,k₀,_,g₀⟩ := j
  have k := k₀ _ (.refl _)
  have h₀ := k.taped.built
  have v : (Collect.extract (Roll.layer z)).1 = β.nodes := by
    change 0 + β.nodes = (Collect.extract (Roll.layer z)).1 at len
    rwa [zero_add,eq_comm] at len
  have mat_eq : mat A₀ = M := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change mat A₀ (axis F i) = M (axis F i)
    have g₁ := g₀.axis_at i (Set.mem_univ i)
    rw [basisElt,h₀.axis] at g₁
    simpa only [first_atom] using congrArg firstVec g₁
  have clean : ∀ i j, f i = f j → B.B i j = 0 :=
    fun i j v => a.clean i j ((home_iff _ _ _).mp v)
  have u₀ := whole m.chart (L:=Set.univ) (fun _ => iff_of_true trivial trivial)
    (fun i h => (h trivial).elim) (zone ▸ h₀.confined) g₀
  refine ⟨β,zone,d,v,?_,P,A₀,matrixForm B.form,k,mat_eq,?_,?_,?_,?_⟩
  · ext i j; exact m.all i j
  · intro i j;exact (a.root.priced i).lower j
  · intro i j v;rw [matrix_at,clean _ _ (e i j v)]
  · intro i j v;rw [matrix_at,m.exterior (mt (l i trivial j trivial) v)]
  ext i j
  exact (u₀.project h₀.confined.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
    (restore_entry m.chart clean B.form _ _)

end

end

end NR53.Repair.Actual
