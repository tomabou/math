import NR53.TieLabGroupRun
import NR53.SpinSeparate

/-! A simultaneous release uses one signal vector in each of several disjoint subproblems. Matrix multiplication within a subproblem commutes with its coordinate projection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
section
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {w : Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k l : H}

def isolate (q : Fin n → Y) (w : Y) (x : Fin n → F) (i : Fin n) : F :=
  if q i = w then x i else 0

def select (A : Hubs B H) (q : Fin n → Y) (w : Y) (t : U → F) (a : U) : F :=
  if q (A.tip a) = w then t a else 0

structure Partitioned (q : Fin n → Y) (A : Hubs B H) : Prop where
  homogeneous : Groups q A
  sparse : Internal q B.B

theorem isolate_dot (q : Fin n → Y) (w : Y) (x y : Fin n → F) :
    isolate q w x ⬝ᵥ y = x ⬝ᵥ isolate q w y := by
  apply sum_congr rfl
  intro i _
  by_cases h : q i = w <;> simp [isolate,h]

theorem selected_firm (A : Hubs B H) (q : Fin n → Y) (w : Y)
    (h : B.Firm t) : B.Firm (select A q w t) := by
  intro s
  have e : B.part (select A q w t) s = B.part t (s.filter fun a => q (A.tip a) = w) := by
    simp only [Family.part,select,sum_filter,ite_smul,zero_smul]
  rw [e]
  exact h _

/-! Masking a simultaneous response only removes elementary directions outside its group. Signs of off-diagonal directions are immaterial. -/
namespace Partitioned
variable (a : Partitioned q A)

section

include a

theorem local_vec (h : q i = w) (x : Fin n → F) :
    (B.B *ᵥ isolate q w x) i = (B.B *ᵥ x) i := by
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases b : B.B i j = 0
  · simp only [b,zero_mul]
  rw [isolate,ite_eq_left ((a.sparse i j b).symm.trans h)]

theorem select_step (w : Y) (x : Fin n → F) (t : U → F) :
    B.L (select A q w t) *ᵥ (B.c + B.B *ᵥ isolate q w x) =
      isolate q w (B.L t *ᵥ (B.c + B.B *ᵥ x)) := by
  ext i
  simp only [Family.L,Family.part,sum_mulVec,Finset.sum_apply,isolate]
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro u _
  by_cases h : A.ofAxis i = A.tag u
  · have r : q i = q (A.tip u) := a.homogeneous _ _ h
    by_cases b : q (A.tip u) = w
    · have c : q (A.hub (A.tag u)) = w :=
        (a.homogeneous _ _ (A.own (A.tag u))).trans b
      rw [ite_eq_left (r.trans b),select,ite_eq_left b,smul_mulVec,smul_mulVec,
        A.act,A.act]
      simp only [Pi.add_apply]
      rw [a.local_vec c,a.local_vec b]
    · simp [r,select,b]
  · simp [smul_mulVec,A.on_tag h]

end

/-! Over an infinite extension, responses of a single group are realized by the same elementary directions with all other coefficients set to zero. -/
section

include a

theorem select_out (w : Y) (h : B.Firm t) :
    isolate q w (B.out t) = B.out (select A q w t) := by
  apply (selected_firm A q w h).good.unique
  rw [a.select_step]
  exact congrArg (isolate q w) (h.good.response B.c)

theorem vanish [Infinite F] (w : Y) (h : A.Blocks univ B.c x) :
    A.Blocks univ B.c (isolate q w x) := by
  apply (A.all_blocks _).mpr
  intro t b
  rw [isolate_dot,a.select_out w b]
  exact (A.all_blocks _).mp h _ (selected_firm A q w b)

end

/-! The observable subspace and its annihilator split over disjoint groups in every characteristic, including over finite fields. -/
section

include a

theorem clipped (w : Y) (h : A.Blocks univ B.c x) :
    A.Blocks univ B.c (isolate q w x) := by
  let L := FractionRing (Polynomial F)
  have : Infinite L := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) L)
  have p : Partitioned q (A.over L) := by
    refine ⟨a.homogeneous,fun i j b => a.sparse i j ?_⟩
    intro e
    apply b
    change algebraMap F L (B.B i j) = 0
    rw [e,map_zero]
  apply (A.blocks_over L ..).mp
  have u : algebraMap F L ∘ isolate q w x = isolate q w (algebraMap F L ∘ x) := by
    ext i
    by_cases t : q i = w <;> simp [isolate,t]
  rw [u]
  exact p.vanish w ((A.blocks_over L ..).mpr h)

end

/-! A nonzero equation on a full component receives all its support from one group. Other groups are invisible with that equation as input. -/
section

include a

theorem row (h : E.full k) (b : E.row k i ≠ 0) (c : E.row k j ≠ 0) : q i = q j := by
  have m : A.Blocks univ B.c (E.row k) := (A.blocks_iff ..).mpr
    fun y z => ((E.span y).mp z).1 k h
  have u := a.clipped (q i) m
  obtain ⟨d,r,e⟩ := E.full_signal (r:=isolate q (q i) (E.row k)) h
    (fun y v t => by rw [dotProduct_comm]; exact (A.blocks_iff ..).mp u y (E.in_space h v t))
    (E.atom b) (by simpa [isolate] using b)
  by_contra g
  exact mul_ne_zero r c (by rw [← e j (E.atom c)];simp [isolate,Ne.symm g])

theorem island (h : E.full k) (b : E.row k i ≠ 0) (v : q i ≠ q j) :
    Island (A.inputRow (E.row k)) (fun l => q (A.hub l) = q j) := by
  have e (m) : q (A.hub (A.ofAxis m)) = q m := a.homogeneous _ _ (A.own _)
  constructor
  · intro r t
    change q (A.hub (A.ofAxis r)) = q j at t
    by_contra n
    exact v ((a.row h b n).trans ((e r).symm.trans t))
  intro r s t u
  by_contra n
  exact t ((e r).trans ((a.sparse r s n).trans ((e s).symm.trans u)))

end

/-! Internal realization excludes zero coordinates from a foreign group as well. Thus a full component cannot join two independent problems. -/
section

include a

theorem enclosed (h : E.full k) (b : E.row k i ≠ 0)
    (e : E.together k (A.ofAxis j)) : q i = q j := by
  by_contra v
  have r : E.row k j = 0 := by by_contra c; exact v (a.row h b c)
  have y := (a.island h b v).blocks (i:=j)
    (show q (A.hub (A.ofAxis j)) = q j from a.homogeneous _ _ (A.own _))
  have t := (E.inside h (axis F j)).mpr (by
    refine ⟨?_,by rw [dot_axis,r]⟩
    intro s f
    have u : s ≠ j := by rintro rfl; exact f e
    simp [axis,u])
  have u := t (axis F j) (fun r _ => y r (subset_univ _))
  rw [axis_dot] at u
  simp [axis] at u

theorem together (e : E.together (A.ofAxis i) (A.ofAxis j)) : q i = q j := by
  by_cases h : E.full (A.ofAxis i)
  · obtain ⟨k,b⟩ := dot_separates (E.nonzero h)
    exact (a.enclosed h b (E.eqv.refl _)).symm.trans (a.enclosed h b e)
  exact a.homogeneous _ _ (E.singleton e h)

end

/-! The actual guide and its sparse row operation respect group labels irrespective of the chosen representative or tie order. -/
section

include a

theorem same_pin (g : Guide E) (e : g.stage.pin i = g.stage.pin j) : q i = q j :=
  a.together (g.group.mp (g.joined.mp e))

theorem sparse_slide (g : Guide E) : Internal q (slide g) := by
  intro r s h
  rcases slide_cases g h with e|⟨_,rfl,_⟩
  · rw [e]
  exact a.together (g.of_who r)

end

end Partitioned

/-! Restricting to tight contacts and coalescing with the current guide keep the physical groups separate. -/
section
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
namespace Partitioned
variable (a : Partitioned q A)

section

include a

theorem tight (y : Drive F) : Partitioned q (startHubs A y) := by
  refine ⟨a.homogeneous,fun i j h => a.sparse i j ?_⟩
  change (trimmed B y.1.2).B i j ≠ 0 at h
  rw [trim_at] at h
  split at h
  · exact h
  exact (h rfl).elim

theorem clustered (b : Look A z P₀) : Groups q b.parts :=
  fun _ _ e => (a.tight _).same_pin b.guide (congrArg Subtype.val e)

theorem outside (b : Look A z P₀) : Internal q (b.guide.outside B.B) := by
  intro i j e
  apply internal_transport ((a.tight _).sparse_slide b.guide) a.sparse i j
  rw [slide_contact]
  rw [Guide.outside,Matrix.of_apply] at e
  split at e
  · exact e
  exact (e rfl).elim

end

/-! Opening several expiring nodes adds contacts only inside their existing groups. The tick matrix and the next cabinet therefore inherit the partition. -/
section

include a

theorem reverse (b : Look A z P₀) : Internal q (unfoldRows b.parts b.peel.coeff) :=
  fun i j e => a.clustered b i j (unfold_internal _ i j e)

theorem tick (b : Look A z P₀) : Internal q (TickMatrix b) :=
  (a.reverse b).comp ((a.tight _).sparse_slide b.guide)

theorem step (b : Look A z P₀) : Partitioned q b.peel.hubs := by
  constructor
  · intro i j h
    apply a.clustered b i j
    have e : b.peel.pin i = b.peel.pin j := congrArg Subtype.val h
    rw [← b.peel.parent i,← b.peel.parent j,e]
  intro i j h
  by_cases e : b.parts.ofAxis i = b.parts.ofAxis j
  · exact a.clustered b i j e
  apply internal_transport (a.reverse b) (a.outside b) i j
  change b.peel.mat i j ≠ 0 at h
  rw [b.peel.mat_at,Peel.K,Matrix.of_apply,ite_eq_right e,zero_add] at h
  rw [unfold_contact]
  exact h

end

/-! The terminal roots remain within their original groups over the full movement, with independently released signals. -/
section

include a

theorem after (j : Walk A z P₀ z') : StableGroups q z' := by
  induction j with
  | stop b _ => exact (stable_groups b).mpr a.homogeneous
  | step w _ ih => exact ih (a.step w)

end

end Partitioned
end

end

/-! An exterior output that is nonzero has a unique signed charge. This remains true for a derived output with a vanishing tight part. -/
section
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F H : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {L : Set (Fin n)} {j : Fin n}
  {P Q : FamilyOut F (Fin n)} {w b u a f : ℤ}
  {x y z : Ext F (Fin n → F)} {d : Plate F n} {h : Fin n → Pile F}

theorem one_charge (g : Exposure p s w b x y) (v : Exposure r s u a x z)
    (l : x ≠ 0) : b = a := by
  by_contra e
  let T := fun q : Ext F (Fin n → F) =>
    ∃ w b u a y z, Exposure p s w b q y ∧ Exposure r s u a q z ∧ b ≠ a
  apply l
  apply Spin.separate T _ _ x ⟨_,_,_,_,_,_,g,v,e⟩
  · rintro q ⟨_,_,_,_,_,_,m,t,j⟩
    by_contra h
    exact j ((m.scalar.1 h).2.trans (t.scalar.1 h).2.symm)
  rintro i q ⟨_,_,_,_,_,_,m,t,j⟩
  exact ⟨_,_,_,_,_,_,m.cut_pair (priced_coord _ _ i),t.cut_pair (priced_coord _ _ i),
    fun e => j (add_left_cancel e)⟩

theorem zero_tight (g : Exposure p s w b (0 : Ext F (Fin n → F)) y) : y = 0 := by
  let T := fun q : Ext F (Fin n → F) => ∃ w b, Exposure p s w b 0 q
  apply Spin.separate T _ _ y ⟨_,_,g⟩
  · rintro q ⟨_,_,m⟩
    rw [m.scalar.2,map_zero,ite_self]
  rintro i q ⟨_,_,m⟩
  have c := m.cut_pair (priced_coord _ _ i)
  rw [map_zero] at c
  exact ⟨_,_,c⟩

/-! Add a constant to all row prices and subtract the same constant from all column prices. The fee changes by that constant times the signed charge. -/
def offset (s : Fin n → ℤ) (f : ℤ) (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  p i + s i * f

theorem offset_exposure (f : ℤ) (v : Exposure p s w b x y) :
    Exposure (offset s f p) s (w+b*f) b x y := by
  induction v with
  | nil => simpa using (Exposure.nil (p:=offset s f p) (s:=s) (F:=F))
  | zero => exact .zero
  | add _ _ g d => exact g.add d
  | scale r _ g => exact g.scale r
  | up _ e g => exact g.up (by omega)
  | left i _ g => exact (g.left i).change (by unfold offset;ring) rfl

theorem offset_stretch (s p : Fin n → ℤ) (f e : ℤ) (i : Fin n) :
    offset s f (stretch p i e) = stretch (offset s f p) i e := by
  ext z
  simp only [offset,stretch]
  split <;> omega

/-! Restrict a recorded contact matrix to the node before using charge conservation. No legality assumption is needed on entries outside the node. -/
theorem contract_charge (m : d.Inside s j L P) (e : OnAxes L x) (v : Exposure p s w b x y) :
    Exposure 0 s 0 b ((matrixForm d.alt).C x) ((matrixForm d.alt).C x) := by
  let A := (matrixForm d.alt).pull (Wedge.mask F L)
  have r (i k) : A.val (axis F i) (axis F k) =
      (matrixForm d.alt).val (Wedge.mask F L (axis F i)) (Wedge.mask F L (axis F k)) := rfl
  have t : Legal 0 s A := by
    intro i k h
    rw [r,mask_axis,mask_axis] at h
    by_cases l : i ∈ L
    · by_cases u : k ∈ L
      · rw [ite_eq_left l,ite_eq_left u,matrix_at] at h
        exact ⟨by simp,(m.legal i l k u h).2⟩
      simp [u] at h
    simp [l] at h
  have u : A.C x = (matrixForm d.alt).C x := e.form_eq (fun i l k g =>
    by rw [r,mask_axis,mask_axis,ite_eq_left l,ite_eq_left g])
  have q := v.forget_weight.contract t.zero_slack
  rw [u] at q
  exact q.forget_weight

/-! The pinned shear preserves every nonzero child charge, even when the source is a sum of exterior products. -/
theorem expose_charge (m : d.Inside s j L P) (e : OnAxes L x) (v : Exposure p s w b x y) :
    Exposure 0 s 0 b (d.expose j x) (d.expose j x) := by
  let C := (matrixForm d.alt).C x
  let M := (d.lift j).comp (Wedge.mask F L)
  have c : push M C = d.expose j x := (e.contract _).image_eq (fun i l =>
    by rw [show M (axis F i) = d.lift j (Wedge.mask F L (axis F i)) from rfl,mask_axis,ite_eq_left l])
  rw [← c]
  apply (contract_charge m e v).transport
  intro i
  rw [show M (axis F i) = d.lift j (Wedge.mask F L (axis F i)) from rfl,mask_axis]
  split
  next g =>
    rw [d.axis_at,map_add,map_smul]
    have a := Exposure.atom (F:=F) 0 s i
    by_cases z : d.scalar i = 0
    · rw [z,zero_smul,add_zero];exact a
    exact a.add (((Exposure.atom 0 s j).scale _).change rfl (m.price i g z).2)
  rw [map_zero,map_zero]
  exact .zero

end

end NR53.Repair.Actual.Middle
