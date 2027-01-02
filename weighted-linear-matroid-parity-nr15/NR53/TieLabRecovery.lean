import NR53.TieLabSeats
import NR53.TieLabTrigger
import NR53.UncutExtraCost

/-! The same actual ranks establish the preference invariant and both order tests used by the event search. -/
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
open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
variable {Y : Type} {q : Fin n → Y} {L : ℕ} {c : Mem F}

section
open Front.Look Branched.Restitch
variable {base : Mem ℕ}

namespace PageProof
variable (v : PageProof y τ r β T A₀ H₀ J C π p g G₀)

include v

set_option maxHeartbeats 800000 in
theorem ranking (lab : ∀ i, y.root i.val = (Recording.label τ i).val)
    (num : Numbered y n base) (prices : ∀ i, π i = y.table.2 i.val)
    (u : Orders y r 0 β π p (tones n y.rows) T A₀) (count : y.count = β.nodes)
    (pairs : respects (Recording.label τ) β) (c : Mem F) (α : ℤ) (L : ℕ) :
    Bands.Ordered n (localInput y c α L) ∧ ∀ pivot t, Begin n (localInput y c α L) base pivot t := by
  obtain ⟨γ,T',e,m,w,_⟩ := u.orient (paired v.tree pairs) (Refill.odd _ _)
  obtain ⟨b,Q,z⟩ := Restitch.complete (localSetup v.size v.rows lab num)
    w (localTag m) (fun i _ => prices i) (count.trans e.nodes.symm)
  have full (i) : i ∈ γ.zone := by rw [e.zone,v.full];trivial
  have eq : b = g := by
    funext i
    exact Fin.ext ((z.live (full i)).head.symm.trans
      ((v.partAt (v.fixed i)).live i rfl).head)
  subst b
  constructor
  · intro i
    change Bands.Tree (side (small n y.rows)) (piles n (localInput y c α L)) _ _
    rw [Restart.side_eq,v.piles_eq,v.pin_eq]
    exact (z.part _ (z.split.inside _ (full i))).bands
  intro pivot t i
  rw [v.piles_eq,v.pin_eq,v.price_eq]
  exact num.beginPart (z.part _ (z.split.inside _ (full i))).safe pivot t

end PageProof

/-! The abstract stack and the numerically supplied source and table define a single admissible event search. -/
section
variable {grid : Grid F}
namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K)

include e h

set_option maxHeartbeats 1000000 in
theorem prepare
    (v : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted s d K f) W)
      (transport D (adjusted s d K f)) π p g G₀)
    (rows : y.rows = a)
    (src : ∀ i : Fin n, c i.val = (D *ᵥ center s f) i)
    (view : Uncut.Depicts a (transport D (adjusted s d K f)) (D *ᵥ center s f) grid)
    (pos : 0 < L) (num : Numbered y n base)
    (order : Bands.Ordered n (localInput y c (P s) L))
    (beg : ∀ pivot t, Begin n (localInput y c (P s) L) base pivot t) :
    Uncut.Extra.Prepared n (localInput y c (P s) L) (grid,base) := by
  have mon : MonoRow (rowBits n y.rows) (color s) (D *ᵥ center s f) := by
    rw [rows];exact e.mono h
  refine ⟨Restart.Tips g,Restart.Main g,inferInstance,_,v.hubs (D *ᵥ center s f),Restart.outputs g G₀,
    Uncut.change (adjusted s d K f) W,Recording.label τ,
    transport D (adjusted s d K f),mat A₀,v.stacked src ⟨_,mon⟩ (e.source h),order,⟨pos,?_,num.num,fun _ => beg _ _⟩,?_,?_⟩
  · rw [v.piles_eq];exact fun i => (v.past i).1
  · rw [v.piles_eq];exact v.uncut
  change Uncut.Depicts y.rows (transport D (adjusted s d K f)) (D *ᵥ center s f) grid
  rw [rows];exact view

end ChildrenAt
end

end

/-! Labels of disjoint repair problems can be kept on a common set of axes. Artificial release times in the proof do not appear in the run. -/
section
variable {i j k : Fin n} {r₀ : Fin n → Y}

def Confines (q : Fin n → Y) (s : Fin n) (x : Fin n → F) :=
  ∀ i, x i ≠ 0 → q i = q s

def Groups (q : Fin n → Y) (A : Hubs B H) := ∀ i j, A.ofAxis i = A.ofAxis j → q i = q j

def StableGroups (q : Fin n → Y) (z : Cabinet F) :=
  ∀ i j, currentPin n z i = currentPin n z j → q i = q j

structure Enclosed (q : Fin n → Y) (s : Fin n) (A : Hubs B H) : Prop where
  same : Groups q A
  table : Internal q B.B
  vector : Confines q s B.c

theorem internal_id (q : Fin n → Y) : Internal q (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j h
  by_cases e : i = j
  · rw [e]
  exact (h (Matrix.one_apply_ne e)).elim

theorem internal_transport (v : Internal q D) (h : Internal q K) :
    Internal q (transport D K) := by
  intro i j t
  obtain ⟨k,l,a,b,m⟩ := transport_trace t
  rw [v i k a,v j l b,h k l m]

theorem Confines.transform (u : Confines q s x) (v : Internal q D) :
    Confines q s (D *ᵥ x) := by
  intro i g
  obtain ⟨k,b,t⟩ := vec_trace g
  exact (v i k b).trans (u k t)

def release (q : Fin n → Y) (k : Fin n) (t : ℤ) (i : Fin n) : ℤ :=
  if q i = q k then t+1 else 0

theorem separate_release (s : Fin n) (h : q i ≠ q j) (b : 0 ≤ t) :
    ∃ k, q k ≠ q s ∧ release q k t i ≠ release q k t j ∧
      (t < release q k t i ∨ t < release q k t j) := by
  by_cases e : q i = q s
  · refine ⟨j,fun a => h (e.trans a.symm),?_⟩
    simp [release,h];omega
  refine ⟨i,e,?_⟩
  simp [release,Ne.symm h];omega

theorem stable_groups (w : Stacked A z P₀) :
    StableGroups q z ↔ Groups q A := by
  unfold StableGroups Groups
  rw [(Phys.printed w.root.data).1]
  simp only [home_iff]

/-! A separate release time for an arbitrary inactive group proves that an actual tick cannot couple that group to any other. -/
namespace Enclosed
variable (v : Enclosed q s A) (w : Look A z P₀)

include v w

theorem wait_for (e : q k ≠ q s) :
    let d := release q k (elapsed z)
    Late d (elapsed z) (TickMatrix w) ∧ Linked w.peel.hubs d (elapsed z) ∧
    Across d (elapsed z) w.peel.family.B (transport (TickMatrix w) B.B) ∧
    w.peel.family.c = TickMatrix w *ᵥ B.c := by
  let d := release q k (elapsed z)
  let P := evalAt n z.1.1.1.2
  let α := -z.1.1.2.1
  have equal (i j) (a : q i = q j) : d i = d j := by simp [d,release,a]
  have h : Separated d P B.B := fun i j a b => (a (equal i j (v.table i j b))).elim
  have m : Timed d P α B.c := by
    intro i a
    have b : d i = 0 := ite_eq_right (fun u => e (u.symm.trans (v.vector i a)))
    have r := w.state.root.base i a
    rw [b,add_zero]
    change -z.1.1.2.1 ≤ z.1.1.1.2 i.val
    omega
  have r : Frame d P α B.B B.c A z 0 1 := by
    refine ⟨.zero (internal_id _) Carries.ident isUnit_one,fun i j b _ => equal _ _ (v.same i j b),
      ?_,?_,?_⟩
    · intro i j _ _;simp [transport]
    · simp
    simp [α]
  have u := r.step h m w
  rw [Matrix.mul_one,zero_add] at u
  exact ⟨(u.route.control h m).1.localize,u.linked,u.contacts,u.source⟩

theorem tick : Internal q (TickMatrix w) := by
  intro i j t
  by_contra h
  obtain ⟨k,e,l,b⟩ := separate_release s h (Int.natCast_nonneg (elapsed z))
  exact l ((v.wait_for w e).1 i j t b)

theorem next : Enclosed q s w.peel.hubs := by
  refine ⟨?_,?_,?_⟩
  · intro i j t
    by_contra h
    obtain ⟨k,e,l,b⟩ := separate_release s h (Int.natCast_nonneg (elapsed z))
    exact (v.wait_for w e).2.1.ne l b t
  · intro i j t
    by_contra h
    obtain ⟨k,e,l,b⟩ := separate_release s h (Int.natCast_nonneg (elapsed z))
    rw [(v.wait_for w e).2.2.1 i j l b] at t
    exact h (internal_transport (v.tick w) v.table i j t)
  intro i t
  by_contra h
  rw [(v.wait_for w h).2.2.2] at t
  exact h (v.vector.transform (v.tick w) i t)

omit w in
theorem after (j : Walk A z P₀ z') : StableGroups q z' := by
  induction j with
  | stop a _ => exact (stable_groups a).mpr v.same
  | step w _ ih => exact ih (v.next w)

end Enclosed

/-! The owners of the top parts can be tested on the actual recorded domains. This test is independent of the particular proof interpreting a postorder tape. -/
section

def Contained (q : Fin n → Y) (β : Spin.Structure (Fin n)) :=
  ∀ i j, β.together i j → q i = q j

def GroupedRows (q : Fin n → Y) (κ : Replace.Packet F) (a b : ℕ) :=
  ∀ o, a ≤ o → o < b → ∀ i j, (Branched.orderTag n κ).zone o i →
    (Branched.orderTag n κ).zone o j → q i = q j

variable {o : ℕ}

theorem write_groups (k : Taped (Branched.orderTag n κ).Known r o β π p σ T A₀)
    (b : Contained q β) : GroupedRows q κ o (o+β.nodes) := by
  induction k with
  | void | pair => intro o a y;rw [Spin.Structure.nodes] at y;omega
  | @merge o γ η _ _ _ _ _ _ _ _ _ _ m e =>
    intro t a y
    rw [Spin.Structure.nodes,← Nat.add_assoc] at y
    by_cases w : t < o+γ.nodes
    · exact m (fun i j v => b i j (.inl v)) t a w
    exact e (fun i j v => b i j (.inr v)) t (le_of_not_gt w) y
  | @raise o γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry m =>
    intro t a y
    rw [Spin.Structure.nodes,← Nat.add_assoc] at y
    by_cases w : t = o+γ.nodes
    · subst t
      intro i j u z
      exact b i j ⟨(entry.area _).mp u,(entry.area _).mp z⟩
    exact m (fun i j v => b i j (Spin.Structure.member v)) t a (by omega)
  | adjust _ _ _ m => exact m b

theorem read_groups (k : Taped (Branched.orderTag n κ).Known r o β π p σ T A₀)
    (t : GroupedRows q κ o (o+β.nodes)) (b : respects root β)
    (u : ∀ i j, root i = root j → q i = q j) : Contained q β := by
  induction k with
  | void => intro _ _ e;exact e.elim
  | @pair _ i j _ _ _ _ _ _ =>
    have a (l) (e : l ∈ ({j,i} : Set (Fin n))) : q j = q l := by
      rcases e with rfl|rfl
      · rfl
      exact u _ _ b
    exact fun _ _ h => (a _ h.1).symm.trans (a _ h.2)
  | @merge o γ η _ _ _ _ _ _ _ _ _ _ m e =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at t
    intro i j h
    rcases h with l|l
    · exact m (fun x y z => t x y (by omega)) b.1 i j l
    exact e (fun x y z => t x (by omega) z) b.2 i j l
  | @raise o γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry _ =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at t
    exact fun i j h => t _ (Nat.le_add_right _ _) (Nat.lt_succ_self _) _ _
      ((entry.area i).mpr h.1) ((entry.area j).mpr h.2)
  | adjust _ _ _ m => exact m t b

theorem Footprint.contained (w : Footprint r κ β root π p σ J C M)
    (t : GroupedRows q κ 0 κ.1) (u : ∀ i j, root i = root j → q i = q j) :
    Contained q β := by
  obtain ⟨_,_,_,k,_⟩ := w.saved
  exact read_groups k.taped (by rw [Nat.zero_add,← w.size];exact t) w.pairs u

end

/-! An extraction from a stack respecting the partition is grouped, even if the history used unobserved axes. -/
section
open Phys.Reader.Collect Roll

set_option maxHeartbeats 800000 in
theorem grouped_roll (a : Stacked A z P₀) (b : Binary root)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i)) (v : StableGroups q z) :
    let κ := Collect.extract (Roll.layer (Uncut.thin z))
    GroupedRows q κ 0 κ.1 := by
  let p := evalAt n z.1.1.1.2
  let s := Front.paint n z.1.1
  let h := piles n z
  let f := Wedge.home A
  let T := fun k => P₀ (A.ofAxis k)
  have report : Roll.Shows (Roll.layer z) s p h f := by
    refine ⟨a.root.data.length,?_,a.root.data.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    simp [s,Front.paint,side,small,Roll.layer]
    rfl
  have shelves (k) (u : k ∈ centers f Set.univ) : Shelf s p h k (part f k) (T k) := by
    rw [segment _ u.2]
    have r := a.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from u.2] at r
    exact r
  obtain ⟨γ,j,y,_⟩ := ByOwner.full (L:=Set.univ) b m.chart B.form
    (fun i j m => a.clean i j ((home_iff _ _ _).mp m)) t (fun _ => iff_of_true trivial trivial)
    (fun _ e => (e trivial).elim) paint_odd report shelves
  obtain ⟨_,_,_,u,_⟩ := j.stored
  have g := write_groups u.taped (q:=q)
    (fun i k e => (stable_groups a).mp v i k ((home_iff _ _ _).mp (y i k e)))
  have c : Collect.extract (Roll.layer (Uncut.thin z)) = Collect.extract (Roll.layer z) :=
    Collect.Splitter.strip_extract (Roll.layer z)
  dsimp only
  rw [c,j.length]
  rwa [zero_add] at g

end

/-! The forward map of every saved forest preserves any partition containing its top parts. Its inverse restricts separately to each class. -/
def LocalMap (q : Fin n → Y) (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  ∀ i, Phys.Within {j | q j = q i} (M (axis F i))

theorem LocalMap.apply (v : LocalMap q M) (u : Phys.Within {j | q j = q i} x) :
    Phys.Within {j | q j = q i} (M x) :=
  u.applied (fun j t => (v j).widen (fun k r => (show q k = q j from r).trans t))

theorem LocalMap.comp (v : LocalMap q M) (u : LocalMap q N) : LocalMap q (M.comp N) :=
  fun _ => v.apply (u _)

theorem LocalMap.preimage (v : LocalMap q M) (u : Function.Injective M) (i : Fin n) :
    ∃ x, Phys.Within {j | q j = q i} x ∧ M x = axis F i := by
  let S := Phys.confined F {j | q j = q i}
  have stable : ∀ x ∈ S, M x ∈ S := fun _ r => v.apply r
  let f : S →ₗ[F] S := M.restrict stable
  have y : Function.Injective f := fun _ _ e => Subtype.ext (u (congrArg Subtype.val e))
  have p : axis F i ∈ S := Phys.Within.simple (L:={j | q j = q i}) rfl
  obtain ⟨z,m⟩ := LinearMap.surjective_of_injective y ⟨_,p⟩
  exact ⟨z.val,z.property,congrArg Subtype.val m⟩

theorem local_map {X : Set (Fin n)} (z : Spin.Confined A₀ X)
    (m : ∀ i ∈ X, ∀ j ∈ X, q i = q j) : LocalMap q (mat A₀) := by
  intro i
  by_cases a : i ∈ X
  · intro j y
    exact m _ (by by_contra h;exact y (z.interior a h)) i a
  rw [z.axis a]
  exact Phys.Within.simple rfl

theorem local_built (e : Built r β π p σ T A₀) (u : Contained q β) :
    LocalMap q (mat A₀) := by
  induction e with
  | void | pair =>
    exact local_map (confined_id F ∅) (by simp)
  | merge v _ _ p t =>
    rw [unit_mat v.operator v.confined.one]
    exact (t (fun i j z => u i j (.inr z))).comp (p (fun i j z => u i j (.inl z)))
  | raise g a b c d e f k l _ =>
    exact local_map (Built.raise g a b c d e f k l).confined (fun _ t _ y => u _ _ ⟨t,y⟩)
  | adjust _ _ _ k => exact k u

theorem Footprint.map_local (w : Footprint r κ β root π p σ J C M) (u : Contained q β) :
    LocalMap q M ∧ Function.Injective M := by
  obtain ⟨_,_,_,k,rfl,_⟩ := w.saved
  exact ⟨local_built k.taped.built u,(mat_bij k.taped.built.operator
    (vac_ne k.taped.built.confined.one)).1⟩

/-! Locality passes between the maps on primal axes and the dual matrices on contact columns. No inverse is computed to test the property. -/
theorem Pulls.local (h : Pulls D M W) (v : LocalMap q M) (w : Internal q D) :
    LocalMap q W := by
  intro i j t
  rw [← h] at t
  obtain ⟨k,a,b⟩ := vec_trace t
  exact (w k j a).symm.trans (v i k b)

theorem Pulls.recover (h : Pulls D M W) (v : LocalMap q M) (u : Function.Injective M)
    (w : LocalMap q W) : Internal q D := by
  intro i j t
  obtain ⟨x,a,e⟩ := v.preimage u i
  have g : W x j ≠ 0 := by
    rw [← h,e]
    exact fun r => t ((dot_axis _ i).symm.trans r)
  exact (show q j = q i from w.apply a j g).symm

theorem internal_change (s : Fin n) (u : Confines q s (center s f)) :
    Internal q (changeAt s (summed f)) := by
  have c : Internal q (1 * changeAt s (summed f)) := by
    intro i j v
    by_cases d : j = s
    · subst j
      rw [pivot_column,Matrix.one_mulVec] at v
      exact u _ v
    rw [unchanged_column _ _ d] at v
    exact internal_id _ _ _ v
  rwa [Matrix.one_mul] at c

theorem local_chain (x : LocalMap q W) (b : Confines q s (center s f)) :
    LocalMap q (chainMap s f W) :=
  Pulls.local (D:=changeAt s (summed f)) (fun _ => rfl) x (internal_change _ b)

theorem internal_inverse (v : Internal q D) : Internal q D⁻¹ := by
  intro i j t
  let P := fun k => if q k = q j then (1:ℤ) else 0
  have e : Carries P P D := by
    intro k l z
    rw [show P k = P l from by simp [P,v k l z]]
  have h := e.inverse rfl i j t
  by_contra g
  simp [P,g] at h

end

end NR53.Repair.Actual
