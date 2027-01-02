import NR53.TieLabBlockSolver

/-! Represent every updated gauge by two coefficients and one other address per real axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}
variable {V₀ : Selection p} {τ₀ : Reprice.Task (↥V₀) m}
  {π₀ P₁ Q₁ σ₀ : Fin m → ℤ} {n₀ : ℕ} {κ₀ : Replace.Packet F}
  {Y₁ : FamilyOut F (Fin m)} {x₀ : Refill.File F}
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {x : Sparse.Input F} {y : Sparse.Stage F} {init π' : Fin n → ℤ} {c b : ℕ}
  {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
open Phys.Reader.Collect.ByOwner
variable {op op' : Sparse.Diagonal F} {κ' : Replace.Packet F} {d k₁ k₂ l o : ℕ}
  {P' Q' σ' : Fin n → ℤ} {P₁' : FamilyOut F (Fin n)}

def Line (op : Sparse.Diagonal F) (G : Matrix (Fin n) (Fin n) F) (i : Fin n) :=
  ∃ j : Fin n, (op i.val).1 = j.val ∧ ∀ k, G i k =
    (op i.val).2.1 * axis F i k + (op i.val).2.2 * axis F j k

theorem Line.self (v : op i.val = (i.val,1,0)) : Line op 1 i := by
  refine ⟨i,by rw [v],?_⟩
  intro k
  simp [v,axis,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem Line.unchanged (g : Line op G i) (h : G i = G' i) : Line op G' i := by
  obtain ⟨j,v,x⟩ := g
  exact ⟨j,v,fun k => (congrFun h.symm k).trans (x k)⟩

def AtPiece (e : Fin m ↪ Fin n) (op src : Sparse.Diagonal F) :=
  ∀ i : Fin m, ∃ j : Fin m, (src i.val).1 = j.val ∧
    op (e i).val = ((e j).val,(src i.val).2)

theorem AtPiece.line (v : AtPiece e op op') (u : Sparse.GaugeAt τ₀ op' G₀)
    (i : Fin m) : Line op (inflate e G₀) (e i) := by
  obtain ⟨j,h,f⟩ := v i
  have d : j = peer τ₀ i := Fin.ext (h.symm.trans (u.partner i))
  refine ⟨e j,by rw [f],?_⟩
  intro k
  rw [f]
  by_cases t : k ∈ Set.range e
  · obtain ⟨k,rfl⟩ := t
    rw [inflate_at,← u.action]
    simp only [axesMap,byPair,Matrix.of_apply,axis,Pi.single_apply,e.injective.eq_iff,d]
  have y : k ≠ e i := fun b => t ⟨_,b.symm⟩
  have z : k ≠ e j := fun b => t ⟨_,b.symm⟩
  rw [(inflate_block _ _).outer (.inr t),Matrix.one_apply,ite_eq_right y.symm]
  simp [axis,y,z]

/-! Disjoint postorder intervals contribute branch length only to their own axes. -/
def duration (κ : Replace.Packet F) (c l i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range l, if (κ.2.1.2 (c+k)).2.2.2.2 i then
    (κ.2.1.2 (c+k)).2.2.2.1.toNat else 0

theorem duration_all (κ : Replace.Packet F) (i : ℕ) :
    duration κ 0 κ.1 i = spanAt κ i := by simp [duration,spanAt,partialSpan]

theorem duration_add (κ : Replace.Packet F) (c l o i : ℕ) :
    duration κ c (l+o) i = duration κ c l i + duration κ (c+l) o i := by
  simp only [duration,sum_range_add,Nat.add_assoc]

theorem restricted (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀)
    (v : c ≤ o) (u : o < c+α.nodes) :
    ∀ ⦃i⦄, (orderTag n κ).zone o i → i ∈ α.zone := by
  induction h with
  | void => simp [Spin.Structure.nodes] at u;omega
  | pair => simp [Spin.Structure.nodes] at u;omega
  | @merge c α β _ _ _ _ _ _ _ _ _ _ f g =>
    rw [Spin.Structure.nodes] at u
    by_cases t : o < c+α.nodes
    · exact fun _ w => Or.inl (f v t w)
    exact fun _ w => Or.inr (g (le_of_not_gt t) (by omega) w)
  | @raise c α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w f =>
    rw [Spin.Structure.nodes] at u
    rcases Nat.eq_or_lt_of_le (show o ≤ c+α.nodes by omega) with rfl|t
    · exact fun i b => (w.area i).mp b
    exact f v t
  | adjust _ _ _ f => exact f v u

theorem duration_off (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀)
    (x : i ∉ α.zone) : duration κ c α.nodes i.val = 0 := by
  refine sum_eq_zero fun k v => ite_eq_right ?_
  exact fun t => x (restricted h (Nat.le_add_right _ k)
    (Nat.add_lt_add_left (mem_range.mp v) c) t)

theorem duration_clip (h : Back.Clip e (orderTag n κ) (orderTag m κ₀) c)
    (i : Fin m) : duration κ c κ₀.1 (e i).val = spanAt κ₀ i.val := by
  refine sum_congr rfl ?_
  intro o t
  have w := mem_range.mp t
  have v : (κ.2.1.2 (c+o)).2.2.2.2 (e i).val = true ↔
      (κ₀.2.1.2 o).2.2.2.2 i.val = true := (h.area o w i).symm
  have u : (κ₀.2.1.2 o).2.2.2.1 = (κ.2.1.2 (c+o)).2.2.2.1 := h.time o w
  rw [u,if_congr v rfl rfl]

/-! A single piece contributes a consecutive interval and a row of the raw gauge at each owned axis. -/
def Assigned (a : Layout p S n) (X : Set (Fin n)) (init π' : Fin n → ℤ) :=
  ∀ i : Fin p, a.leg (i,false) ∈ X →
    π' (a.leg (i,false)) + π' (a.leg (i,true)) =
      init (a.leg (i,false)) + init (a.leg (i,true))

theorem assigned_here (v : Placed a τ₀ e) (t : Tolls τ₀ (init ∘ e))
    (u : Tolls τ₀ (π' ∘ e)) : Assigned a (Set.range e) init π' := by
  rintro i ⟨j,h⟩
  obtain ⟨k,b,r,s⟩ := v.same j
  have k₀ : i = k := congrArg Prod.fst (a.pair (h.symm.trans r))
  subst k
  let y : ↥V₀ := ⟨i,s⟩
  rw [← v y false,← v y true]
  exact (u _).trans (t _).symm

structure Record (a : Layout p S n) (α : Spin.Structure (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (P σ init : Fin n → ℤ) (κ : Replace.Packet F) (c : ℕ)
    (π' : Fin n → ℤ) (κ' : Replace.Packet F) (d l : ℕ) (op : Sparse.Diagonal F) : Prop where
  fees : Assigned a α.zone init π'
  length : ∀ i ∈ α.zone, |π' i - init i| + (duration κ' d l i.val : ℤ) ≤
    (duration κ c α.nodes i.val : ℤ)
  issued : ∃ β U A₁ Q G D O, Kept (orderTag n κ').Known true d β π' Q σ U A₁ ∧
    Shifted a α β P Q σ A₀ A₁ G D O ∧ β.nodes = l ∧
    (∀ V, β.Closed (a.order V)) ∧ (∀ i ∈ α.zone, Line op G i)

/-! The contiguous rows emitted for a replaced top piece retain its charges, gauge, and branch lengths. -/
abbrev page (y : Sparse.Stage F) : Refill.File F := y.1.1.1

structure Saved (e : Fin m ↪ Fin n) (y : Sparse.Stage F)
    (π' : Fin n → ℤ) (κ' : Replace.Packet F) (d : ℕ) (op : Sparse.Diagonal F) : Prop where
  tape : Back.Inserted e (orderTag n κ') (orderTag m (page y).tape) d
  prices : ∀ i : Fin m, π' (e i) = (page y).table.2 i.val
  lines : AtPiece e op y.2

theorem duration_insert (h : Back.Inserted e (orderTag n κ) (orderTag m κ₀) c)
    (i : Fin m) : duration κ c κ₀.1 (e i).val = spanAt κ₀ i.val := by
  refine sum_congr rfl ?_
  intro o t
  have w := mem_range.mp t
  have v : (κ.2.1.2 (c+o)).2.2.2.2 (e i).val = true ↔
      (κ₀.2.1.2 o).2.2.2.2 i.val = true := h.area o w i
  have u : (κ.2.1.2 (c+o)).2.2.2.1 = (κ₀.2.1.2 o).2.2.2.1 := h.time o w
  rw [u,if_congr v rfl rfl]

theorem PieceIn.store (v : PieceIn e τ₀ κ c π σ init J x)
    (z : Saved e y π' κ' d op) (l : Placed a τ₀ e)
    (s : Entire e α) (o : x.file.count = α.nodes)
    (w : Fits e A₀ T₀)
    (t : Sparse.ValidOutput τ₀ x.file η (P ∘ e) (init ∘ e)
          (physical (form T₀)) (inward T₀) (mat T₀) y)
    (odd : ∀ i, σ i % 2 = 1) :
    Record a α A₀ P σ init κ c π' κ' d (page y).count op := by
  obtain ⟨κ₀,π₀,Q₀,G₀,vs',op',g,_,m₀,rfl⟩ := t.realizes
  have out : Back.Inserted e (orderTag n κ') (orderTag m κ₀) d := z.tape
  have y : π' ∘ e = π₀ := funext fun i => (z.prices i).trans (pad_axis _ _ i)
  rw [← y,← Back.back e Q₀ 1] at g
  obtain ⟨β,U,A₁,D,O,h,r,u,f⟩ := restore_one s w l v.signs g out odd
  refine ⟨?_,?_,β,U,A₁,_,_,D,O,h,r,u,f,?_⟩
  · rw [s.size];exact assigned_here l v.toll g.toll
  · rw [s.size]
    rintro _ ⟨i,rfl⟩
    change _ + (duration κ' d κ₀.1 (e i).val : ℤ) ≤ _
    rw [duration_insert out,← o,duration_clip v.area]
    exact g.lengths i
  rw [s.size]
  rintro _ ⟨i,rfl⟩
  exact z.lines.line m₀ i

/-! Ambient prices and signs can be reset outside the support of a replacement. -/
theorem Shifted.change (u : Shifted a α β P Q σ A₀ A₁ G D O)
    (h : ∀ i ∈ α.zone, P i = P' i ∧ Q i = Q' i ∧ σ i = σ' i) :
    Shifted a α β P' Q' σ' A₀ A₁ G D O := by
  have x := u.move
  refine {u with move := ⟨x.size,x.localize,?_,?_,x.nest,x.faces⟩,legal := ?_}
  · intro i b j v
    rw [← (h _ (x.localize.within v b)).1,← (h _ b).2.1]
    exact x.price i b j v
  · intro i j v
    rcases x.localize.side v with rfl|⟨l,r⟩
    · rfl
    rw [← (h i l).2.2,← (h j r).2.2]
    exact x.signs i j v
  intro i j v
  obtain ⟨l,r⟩ := u.within i j v
  rw [← (h i l).2.1,← (h j r).2.1,← (h i l).2.2,← (h j r).2.2]
  exact u.legal i j v

theorem Shifted.renew (u : Shifted a α β P Q σ A₀ A₁ G D O)
    (h : Kept (orderTag n κ').Known true d β π' Q σ P₀ A₁)
    (odd : ∀ i, σ i % 2 = 1) (z : ∀ i ∈ α.zone, Q i = Q' i) :
    Kept (orderTag n κ').Known true d β π' Q' σ P₀ A₁ ∧
      Shifted a α β P Q' σ A₀ A₁ G D O := by
  refine ⟨.adjust h odd ?_,u.change (fun i v => ⟨rfl,z i v,rfl⟩)⟩
  rw [u.move.size]
  exact fun i v => ⟨rfl,z i v,rfl⟩

theorem Record.replace (w : Record a α A₀ P σ init κ c π' κ' d l op)
    (odd : ∀ i, σ i % 2 = 1) (z : ∀ i ∈ α.zone, P i = P' i ∧ σ i = σ' i) :
    Record a α A₀ P' σ' init κ c π' κ' d l op := by
  obtain ⟨β,U,A₁,Q,G,D,O,h,u,len,f,t⟩ := w.issued
  refine ⟨w.fees,w.length,β,U,A₁,Q,G,D,O,.adjust h odd ?_,u.change ?_,len,f,t⟩
  · rw [u.move.size]
    exact fun i v => ⟨rfl,rfl,(z i v).2⟩
  exact fun i v => ⟨(z i v).1,rfl,(z i v).2⟩

/-! Concatenate the postorders of two disjoint updated subforests and combine their gauges. -/
theorem Record.merge
    (u : Record a α A₀ P σ init κ c π' κ' d k₁ op)
    (v : Record a α' E₀ P σ init κ (c+α.nodes) π' κ' (d+k₁) k₂ op)
    (t : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀)
    (w : Kept (orderTag n κ).Known r₀ (c+α.nodes) α' π P σ P₁' E₀)
    (e : Disjoint α.zone α'.zone) (odd : ∀ i, σ i % 2 = 1) :
    Record a (.merge α α') (A₀.trans E₀) P σ init κ c π' κ' d (k₁+k₂) op := by
  obtain ⟨β,U,A₁,Q,G,D,O,h,x,r₁,f₁,t₁⟩ := u.issued
  obtain ⟨γ,V,E₁,R,H,B,C,h',y,r₂,f₂,t₂⟩ := v.issued
  let p := fun i => if i ∈ α.zone then Q i else R i
  obtain ⟨g,z⟩ := x.renew (Q':=p) h odd (fun i b => (ite_eq_left b).symm)
  obtain ⟨g',z'⟩ := y.renew (Q':=p) h' odd
    (fun i b => (ite_eq_right (Set.disjoint_left.mp e.symm b)).symm)
  have b : Disjoint β.zone γ.zone := by rw [x.move.size,y.move.size];exact e
  have s : Kept (orderTag n κ').Known true (d+β.nodes) γ π' p σ V E₁ := by rw [r₁];exact g'
  refine ⟨fun i a => a.elim (u.fees i) (v.fees i),?_,_,_,_,p,_,_,_,.merge g s b,
    z.merge z' e,by rw [Spin.Structure.nodes,r₁,r₂],fun j => ⟨f₁ j,f₂ j⟩,?_⟩
  · intro i a
    rw [Spin.Structure.nodes,duration_add,duration_add]
    rcases a with a|a
    · have b := Set.disjoint_left.mp e a
      have j := duration_off h' (show i ∉ γ.zone by rw [y.move.size];exact b)
      rw [r₂] at j
      rw [j,duration_off w b,Nat.add_zero,Nat.add_zero]
      exact u.length i a
    have b := Set.disjoint_left.mp e.symm a
    have j := duration_off h (show i ∉ β.zone by rw [x.move.size];exact b)
    rw [r₁] at j
    rw [j,duration_off t b,Nat.zero_add,Nat.zero_add]
    exact v.length i a
  rintro i (a|a)
  · exact (t₁ _ a).unchanged (x.localGauge.row_left y.localGauge e a).symm
  exact (t₂ _ a).unchanged
    (x.localGauge.row_else y.localGauge e (Set.disjoint_left.mp e.symm a)).symm

/-! An untouched branch needs only a translation of its row numbers. -/
structure CopyCell (n : ℕ) (κ : Replace.Packet F) (c : ℕ)
    (κ' : Replace.Packet F) (d : ℕ) : Prop where
  bound : d < κ'.1
  area : ∀ i, (orderTag n κ').zone d i ↔ (orderTag n κ).zone c i
  time : (κ'.2.1.2 d).2.2.2.1 = (κ.2.1.2 c).2.2.2.1
  base : (κ'.2.1.2 d).2.2.1 = (κ.2.1.2 c).2.2.1
  pin : (κ'.2.1.2 d).1 = (κ.2.1.2 c).1
  row : (orderTag n κ').col d = (orderTag n κ).col c

def Copies (n : ℕ) (κ : Replace.Packet F) (c : ℕ)
    (κ' : Replace.Packet F) (d l : ℕ) :=
  ∀ k < l, CopyCell n κ (c+k) κ' (d+k)

theorem Copies.equal (f : Copies n κ c κ' d l) (i : Fin n) :
    duration κ' d l i.val = duration κ c l i.val := by
  refine sum_congr rfl ?_
  intro o t
  have a := f _ (mem_range.mp t)
  have v : (κ'.2.1.2 (d+o)).2.2.2.2 i.val = true ↔
      (κ.2.1.2 (c+o)).2.2.2.2 i.val = true := a.area i
  rw [a.time,if_congr v rfl rfl]

theorem Copies.keep (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀)
    (f : Copies n κ c κ' d α.nodes) :
    Kept (orderTag n κ').Known r₀ d α π P σ P₀ A₀ := by
  induction h generalizing d with
  | void => exact .void
  | pair i j k => exact .pair i j k
  | @merge c α β _ _ _ _ _ _ _ x y z p q =>
    refine .merge (p ?_) (q ?_) z
    · exact fun k t => f k (t.trans_le (Nat.le_add_right _ _))
    intro k t
    rw [Nat.add_assoc,Nat.add_assoc]
    exact f _ (Nat.add_lt_add_left t _)
  | @raise c α _ _ _ _ _ _ _ _ _ _ _ b e g m l x v r a y q =>
    have j := f α.nodes (Nat.lt_succ_self _)
    refine .raise (q (fun k t => f _ (Nat.lt_succ_of_lt t))) b e g m l x v r a ?_
    refine ⟨j.bound,fun i => (j.area i).trans (y.area i),j.time.trans y.time,
      j.base.trans y.base,j.pin.trans y.pin,?_⟩
    exact j.row.trans y.row
  | adjust _ o v q => exact .adjust (q f) o v

end NR53.Repair.Actual.Forest
