import NR53.WideLabLedgerWitness
import NR53.DunlinLedgerChain
import NR53.PrintJoint
import NR53.PrintSample
import NR53.GrebeCutInverse
import NR53.GrebeCutOutput
import NR53.ContactForm
import NR53.UncutBasis
import NR53.RepairContact

/-! At entry each archived operator acts on its own cell. Cross-cell entries are supplied by the upper form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew NR53.Branched Phys Front
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n : ℕ} {g h : V} {i j k : Fin n} {B : Base V n} {l : List V}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C C' : Matrix (Fin n) (Fin n) F}
  {A M : Form F (Fin n → F)}
  {G E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {v T : Fin n → Fin n → F}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

def Base.share (B : Base V n) (i j : Fin n) := ∃ g, i ∈ B.area g ∧ j ∈ B.area g

def Base.interior (B : Base V n) (C : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F := fun i j => if B.share i j then C i j else 0

def Base.cells (B : Base V n) (l : List V) := {i | ∃ g ∈ l, i ∈ B.area g}

theorem Base.splitCells (B : Base V n) (g : V) (l : List V) :
    B.cells (g::l) = B.area g ∪ B.cells l := by
  ext i
  simp [Base.cells,or_and_right,exists_or]

theorem Base.distinct (b : g ∉ l) (u : i ∈ B.area g) (y : j ∈ B.cells l) :
    ¬B.share i j := by
  obtain ⟨h,m,q⟩ := y
  rintro ⟨d,t,z⟩
  exact b (((B.eq u t).trans (B.eq z q)).symm ▸ m)

theorem Base.separateCells (B : Base V n) (b : g ∉ l) :
    Disjoint (B.area g) (B.cells l) := by
  refine Set.disjoint_left.mpr ?_
  intro i v y
  exact Base.distinct b v y ⟨g,v,v⟩

theorem Base.share_swap (h : B.share i j) : B.share j i := by
  obtain ⟨g,a,b⟩ := h
  exact ⟨g,b,a⟩

theorem starter_op (F : Type) [Field F] (B : Base V n) (g : V) :
    (starter F B g).op (B.axis g) = LinearEquiv.refl _ _ :=
  bundle_start _

theorem initial_chain (B : Base V n) (U : V → Op) (g : V) (l : List V) :
    chain B U (starter F B) (g::l) = (U g).trans (chain B U (starter F B) l) := by
  rw [chain,starter_op]
  rfl

/-! Products of the archived transformations agree on basis vectors and all their pairwise contacts, including between different blocks. -/
theorem joined_samples (r : ∀ g, Confined (U g) (B.area g))
    (b : ∀ g, Spin.Samples (B.area g) (U g) v C) (a : l.Nodup) :
    let R := chain B U (starter F B) l
    Confined R (B.cells l) ∧ Spin.Samples (B.cells l) R v (B.interior C) := by
  induction l with
  | nil =>
    exact ⟨confined_id _ _,Spin.Samples.flat (fun i m => by simp [Base.cells] at m)
      (fun i m => by simp [Base.cells] at m)⟩
  | cons g l ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp a
    obtain ⟨w,z⟩ := ih d
    have cell : Spin.Samples (B.area g) (U g) v (B.interior C) := by
      refine ⟨(b g).axis_at,?_⟩
      intro i m j n
      rw [(b g).pair_at i m j n,Base.interior,ite_eq_left (show B.share i j from ⟨g,m,n⟩)]
    rw [initial_chain,Base.splitCells]
    refine ⟨(r g).join w,cell.join z (r g) w (B.separateCells h) ?_ ?_⟩
    · exact fun _ x _ y => ite_eq_right (Base.distinct h x y)
    exact fun _ x _ y => ite_eq_right (mt Base.share_swap (Base.distinct h y x))

theorem full_samples (r : ∀ g, Confined (U g) (B.area g))
    (b : ∀ g, Spin.Samples (B.area g) (U g) v C) (a : l.Nodup) (all : ∀ g, g ∈ l)
    (id : ∀ i, (∀ g, i ∉ B.area g) → v i = axis F i) :
    let R := chain B U (starter F B) l
    R 1 = 1 ∧ Spin.Samples Set.univ R v (B.interior C) := by
  obtain ⟨w,d⟩ := joined_samples r b a
  have no (i : Fin n) (m : i ∉ B.cells l) (g : V) : i ∉ B.area g :=
    fun y => m ⟨g,all g,y⟩
  have plain : Spin.Samples (B.cells l)ᶜ (LinearEquiv.refl _ _) v (B.interior C) := by
    refine Spin.Samples.flat (fun i m => id i (no i m)) ?_
    intro i m j _
    exact ite_eq_right (fun ⟨g,h,_⟩ => no i m g h)
  have both := d.join plain w (confined_id _ _) disjoint_compl_right
    (fun _ _ j m => ite_eq_right (fun ⟨g,_,h⟩ => no j m g h))
    (fun i m _ _ => ite_eq_right (fun ⟨g,h,_⟩ => no i m g h))
  rw [Set.union_compl_self] at both
  exact ⟨w.one,both⟩

/-! The ledger and the actual projection have identical regions, including the case of an empty cut list. -/
section
open Branched.Rescan.Period Phys.Bands.Level Rescan.Period.Tables
variable {x : Cabinet F} {root : Fin n → Fin n} {s : Fin n → ℤ}
  {r d H : ℕ} {depth : V → ℕ} {γ : V → Spin.Structure (Fin n)}
  {u : V → Fin n → Fin n → F}

theorem Anchored.members (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) :
    inVirtual (tables n r d H x) i.val = true ↔ ∃ g, i ∈ B.area g := by
  rw [in_virtual q z]
  constructor
  · rintro ⟨j,k,v,m⟩
    obtain ⟨g,rfl⟩ := a.cover _ _ v
    exact ⟨g,by rw [a.region];exact (q.by_cut (a.cuts g).1).mp ((q.by_cut v.1).mpr m)⟩
  rintro ⟨g,m⟩
  rw [a.region] at m
  exact ⟨_,_,a.cuts g,m⟩

theorem Anchored.common (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (fix : ∀ i, root (root i) = root i) :
    let b := tables n r d H x
    inVirtual b i.val = true ∧ Projection.joined root b i = Projection.joined root b j ↔
      B.share i j := by
  dsimp only
  rw [a.members q z]
  constructor
  · rintro ⟨⟨g,h⟩,u⟩
    rw [a.region] at h
    rw [Projection.gather q z (a.cuts g) h] at u
    exact ⟨g,by rwa [a.region],by rw [a.region];exact (Projection.fibre q z fix (a.cuts g)).mp u.symm⟩
  rintro ⟨g,h,k⟩
  refine ⟨⟨g,h⟩,?_⟩
  rw [a.region] at h k
  rw [Projection.gather q z (a.cuts g) h,Projection.gather q z (a.cuts g) k]

/-! Use the archived columns on their individual regions and unit vectors elsewhere. The definition is used only to verify the executed inverse. -/
def Base.pick (B : Base V n) (u : V → Fin n → Fin n → F) (i : Fin n) :=
  if m : ∃ g, i ∈ B.area g then u m.choose i else Skew.axis F i

theorem Base.pick_inside (w : i ∈ B.area g) : B.pick u i = u g i := by
  have t : ∃ g, i ∈ B.area g := ⟨g,w⟩
  rw [Base.pick,dite_eq_left t,B.eq t.choose_spec w]

theorem Base.pick_else (w : ∀ g, i ∉ B.area g) : B.pick u i = Skew.axis F i :=
  dite_eq_right (not_exists.mpr w)

theorem picked_samples (w : Spin.Samples (B.area g) G (u g) C) :
    Spin.Samples (B.area g) G (B.pick u) C := by
  constructor
  · intro i h
    rw [Base.pick_inside h,w.axis_at _ h]
  intro i h j l
  rw [Base.pick_inside h,Base.pick_inside l,w.pair_at _ h _ l]

/-! A single matrix over all old axes inverts the projection at every column. -/
theorem Anchored.inside (a : Anchored B x r d H depth)
    (v : Projection.Inverse x C root r d H T) (w : i ∈ B.area g) :
    Phys.Within (B.area g) (T i) := by
  rw [a.region] at w ⊢
  exact (v i).inside (a.cuts g) w

theorem Anchored.back (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (v : Projection.Inverse x C root r d H T)
    (tree : ∀ g, Phys.Tree C root (past x (depth g)) (B.axis g) (B.area g) (u g))
    (i : Fin n) : colsMap (B.pick u) (T i) = axis F i := by
  by_cases t : ∃ g, i ∈ B.area g
  · obtain ⟨g,y⟩ := t
    have k := a.inside v y
    have l := tree g
    rw [a.region] at l y
    apply Eq.trans (k.same (M:=colsMap (B.pick u)) (N:=colsMap (u g)) ?_)
    · exact (v i).back (a.cuts g) y _ l
    intro j h
    rw [colsMap_axis,colsMap_axis,Base.pick_inside h]
  rw [(v i).plain (mt (a.members q z).mp t),colsMap_axis,Base.pick_else (not_exists.mp t)]

end

/-! Matrix identities for the column change at entry. All identities use a right inverse on individual coordinate vectors. -/
theorem inverse_columns (r : ∀ i, colsMap v (T i) = axis F i) :
    Matrix.of T * Matrix.of v = 1 := by
  ext i j
  have h := congrFun (r i) j
  change (∑ k, v k j * T i k) = axis F i j at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [Matrix.of_apply,axis,Pi.single_apply,eq_comm,
    mul_comm (v _ j)] using h

def transportForm (T : Fin n → Fin n → F) (C : Matrix (Fin n) (Fin n) F) :=
  Matrix.of T * (C * (Matrix.of T)ᵀ)

theorem transport_entry (i j : Fin n) :
    transportForm T C i j = T i ⬝ᵥ C *ᵥ T j := by
  simp only [transportForm,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    dotProduct,Matrix.mulVec]

theorem restore_transport (r : ∀ i, colsMap v (T i) = axis F i) (C : Matrix (Fin n) (Fin n) F) :
    transportForm v (transportForm T C) = C := by
  have e := mul_eq_one_comm.mp (inverse_columns r)
  unfold transportForm
  rw [← Matrix.mul_assoc (Matrix.of T),Matrix.mul_assoc (Matrix.of T * C),
    ← Matrix.transpose_mul,e,Matrix.transpose_one,Matrix.mul_one,
    ← Matrix.mul_assoc,e,Matrix.one_mul]

theorem chain_table (u : ∀ i, colsMap v (T i) = axis F i)
    (q : Spin.Samples Set.univ E v (B.interior C)) (one : E 1 = 1)
    (a : physical M = transportForm T (C - B.interior C)) :
    physical (forestForm M E) = C := by
  ext i j
  rw [q.project one M (Set.mem_univ i) (Set.mem_univ j),Contacts.coordinates,a,
    ← transport_entry,restore_transport u,Matrix.sub_apply,sub_add_cancel]

/-! The projection zeroes exactly the internal contacts. Every nonzero coefficient of an inverse column belongs to the same cell as that column. -/
section
open Branched.Rescan.Period Phys.Bands.Level Rescan.Period.Tables
variable {x : Cabinet F} {root : Fin n → Fin n} {s : Fin n → ℤ}
  {r d H : ℕ} {depth : V → ℕ} {γ : V → Spin.Structure (Fin n)}
  {u : V → Fin n → Fin n → F}

theorem Anchored.locations (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (v : Projection.Inverse x C root r d H T)
    (m : T i j ≠ 0) : i ∈ B.area g ↔ j ∈ B.area g := by
  by_cases k : ∃ h, i ∈ B.area h
  · obtain ⟨h,y⟩ := k
    have p := a.inside v y j m
    exact ⟨fun u => B.eq y u ▸ p,fun u => B.eq p u ▸ y⟩
  rw [(v i).plain (mt (a.members q z).mp k)] at m
  have e : j = i := by
    by_contra h
    exact m (by simp [axis,h])
  rw [e]

theorem Anchored.cross (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (v : Projection.Inverse x C root r d H T)
    (i j : Fin n) :
    transportForm T (C - B.interior C) i j = if B.share i j then 0 else T i ⬝ᵥ C *ᵥ T j := by
  rw [transport_entry]
  have sum (k m : Fin n) (e : T i k ≠ 0) (y : T j m ≠ 0) :
      (C - B.interior C) k m = if B.share i j then 0 else C k m := by
    have t : B.share i j ↔ B.share k m :=
      exists_congr fun _ => and_congr (a.locations q z v e) (a.locations q z v y)
    by_cases u : B.share i j
    · simp only [Matrix.sub_apply,Base.interior,ite_eq_left u,ite_eq_left (t.mp u),sub_self]
    simp only [Matrix.sub_apply,Base.interior,ite_eq_right u,ite_eq_right (mt t.mpr u),sub_zero]
  by_cases b : B.share i j
  · rw [ite_eq_left b]
    apply sum_eq_zero
    intro k _
    by_cases e : T i k = 0
    · rw [e,zero_mul]
    apply mul_eq_zero.mpr
    right
    change (∑ l, (C - B.interior C) k l * T j l) = 0
    apply sum_eq_zero
    intro m _
    by_cases y : T j m = 0
    · rw [y,mul_zero]
    rw [sum k m e y,ite_eq_left b,zero_mul]
  rw [ite_eq_right b]
  apply sum_congr rfl
  intro k _
  by_cases e : T i k = 0
  · rw [e,zero_mul,zero_mul]
  apply congrArg (T i k * ·)
  change (∑ l, (C - B.interior C) k l * T j l) = ∑ l, C k l * T j l
  apply sum_congr rfl
  intro m _
  by_cases y : T j m = 0
  · rw [y,mul_zero,mul_zero]
  rw [sum k m e y,ite_eq_right b]

theorem Anchored.exposed (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (v : Projection.Inverse x C root r d H T) :
    Projection.exposed C root (tables n r d H x) T = transportForm T (C - B.interior C) := by
  ext i j
  rw [Projection.exposed,a.cross q z v]
  simp only [a.common q z fix]

/-! The change on ordinary pairs has disjoint support from the lower cells. Both its rows and its columns are fixed on hidden coordinates. -/
section
open Repair
variable {R P : Matrix (Fin n) (Fin n) F}

def Base.avoids (B : Base V n) (R : Matrix (Fin n) (Fin n) F) :=
  ∀ g, ∀ i ∈ B.area g, ∀ j, R i j = (1 : Matrix (Fin n) (Fin n) F) i j ∧
    R j i = (1 : Matrix (Fin n) (Fin n) F) j i

def Base.contains (B : Base V n) (P : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, P i j ≠ 0 → B.share i j

theorem Base.avoids.stops (a : B.avoids R) (p : B.contains P) :
    R * P = P ∧ P * R = P ∧ P * Rᵀ = P := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    conv_rhs => rw [← Matrix.one_mul P]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    by_cases t : P k j = 0
    · rw [t,mul_zero,mul_zero]
    obtain ⟨g,y,_⟩ := p k j t
    rw [(a g _ y i).2]
  · ext i j
    conv_rhs => rw [← Matrix.mul_one P]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    by_cases t : P i k = 0
    · rw [t,zero_mul,zero_mul]
    obtain ⟨g,_,y⟩ := p i k t
    rw [(a g _ y j).1]
  ext i j
  conv_rhs => rw [← Matrix.mul_one P]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases t : P i k = 0
  · rw [t,zero_mul,zero_mul]
  obtain ⟨g,_,y⟩ := p i k t
  rw [Matrix.transpose_apply,(a g _ y j).2,Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem Base.avoids.keeps (a : B.avoids R) (t : B.contains (P-1)) : R * P = P * R := by
  obtain ⟨x,y,_⟩ := a.stops t
  rw [Matrix.mul_sub,Matrix.mul_one] at x
  rw [Matrix.sub_mul,Matrix.one_mul] at y
  exact sub_left_inj.mp (x.trans y.symm)

/-! An exterior change of basis preserves the interior and does not introduce additional interior entries. -/
theorem Base.avoids.same_inside (a : B.avoids R) (t : B.share i j) :
    Repair.transport R C i j = C i j := by
  obtain ⟨g,m,p⟩ := t
  have h : (R * C) i = C i := by
    ext k
    conv_rhs => rw [← Matrix.one_mul C]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [(a g i m l).1]
  rw [Repair.transport,Matrix.mul_apply]
  conv_rhs => rw [← Matrix.mul_one C,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  rw [h,Matrix.transpose_apply,(a g j p k).1,Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem Base.avoids.unchanged (a : B.avoids R) (C : Matrix (Fin n) (Fin n) F) :
    B.interior (Repair.transport R C) = B.interior C := by
  ext i j
  by_cases h : B.share i j
  · simp only [Base.interior,ite_eq_left h,a.same_inside h]
  simp only [Base.interior,ite_eq_right h]

theorem Base.avoids.still (a : B.avoids R) (C : Matrix (Fin n) (Fin n) F) :
    Repair.transport R (B.interior C) = B.interior C := by
  have h : B.contains (B.interior C) := by
    intro i j t
    by_contra h
    exact t (ite_eq_right h)
  rw [Repair.transport,(a.stops h).1,(a.stops h).2.2]

/-! Normalization of the visible pairs and the inverse on the hidden coordinates commute, including their additive contact terms. -/
theorem Anchored.delta (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (v : Projection.Inverse x C root r d H T) :
    B.contains (Matrix.of T - 1) := by
  intro i j h
  by_cases m : ∃ g, i ∈ B.area g
  · obtain ⟨g,y⟩ := m
    refine ⟨g,y,?_⟩
    by_cases t : i = j
    · exact t ▸ y
    have b : T i j ≠ 0 := by
      simpa only [Matrix.sub_apply,Matrix.of_apply,Matrix.one_apply,ite_eq_right t,sub_zero] using h
    exact a.inside v y j b
  have k := (v i).plain (mt (a.members q z).mp m)
  exfalso
  apply h
  simp [k,axis,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem transport_matrix (T : Fin n → Fin n → F) (C : Matrix (Fin n) (Fin n) F) :
    transportForm T C = Repair.transport (Matrix.of T) C := by
  rw [transportForm,Repair.transport,Matrix.mul_assoc]

theorem Anchored.normalized (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (v : Projection.Inverse x C root r d H T) (k : B.avoids R) :
    Repair.transport R (Projection.exposed C root (tables n r d H x) T) =
      transportForm T (Repair.transport R C - B.interior (Repair.transport R C)) := by
  rw [a.exposed q z fix v,transport_matrix,transport_matrix,Repair.transport_comp,
    k.keeps (a.delta q z v),← Repair.transport_comp,Repair.transport_sub,
    k.still,k.unchanged]

end

end

end NR53.Wedge.Spin.Deferred.Ledger
