import NR53.TieLabRetieRank
import NR53.TieLabStrip
import NR53.PeelTraverse
import NR53.PeelClosed
import NR53.TieLabSpanPack
import NR53.PeelArchive

/-! Recover pair membership inside an arbitrary local repair. Every removed two-axis interval uses the stipulated two endpoints of one original pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Gauge
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
open Wedge.Spin.Fold Branched.Reduce
variable {xs ys : List (Slip F (Fin n))} {z₀ : Reduce.Peel.State F}
  {γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {b₀ : Slip F (Fin n)} {l₀ : X}
  {G : Matrix (Fin n) (Fin n) F} {mp : Mem (ℕ × F × F)} {g : Fin n → Y}

def peer (τ : Reprice.Task X n) (i : Fin n) :=
  if τ.fst (τ.name i) = i then τ.snd (τ.name i) else τ.fst (τ.name i)

@[simp] theorem peer_first (τ : Reprice.Task X n) (k : X) : peer τ (τ.fst k) = τ.snd k := by
  simp [peer]

@[simp] theorem peer_second (τ : Reprice.Task X n) (k : X) : peer τ (τ.snd k) = τ.fst k := by
  simp [peer,τ.diff]

theorem peer_next (τ : Reprice.Task X n) (i : Fin n) : peer τ (peer τ i) = i := by
  rcases τ.pairs i rfl with w|w <;> rw [w] <;> simp

theorem names (τ : Reprice.Task X n) (i j : Fin n) :
    Recording.label τ i = Recording.label τ j ↔ τ.name i = τ.name j :=
  ⟨fun e => by simpa [Recording.label] using congrArg τ.name e,
    fun e => congrArg τ.snd e⟩

theorem partners (τ : Reprice.Task X n) (i : Fin n) :
    Recording.label τ i = Recording.label τ (peer τ i) := by
  apply (names τ _ _).mpr
  unfold peer
  split <;> simp

theorem membership (τ : Reprice.Task X n) (k : X) (i : Fin n) :
    i ∈ [τ.fst k,τ.snd k] ↔ τ.name i = k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨?_,τ.pairs _⟩
  rintro (rfl|rfl) <;> simp

theorem closed (v : respects (Recording.label τ) β) (k : X) : β.Closed [τ.fst k,τ.snd k] := by
  induction β with
  | void => trivial
  | pair i j =>
    rw [Spin.Structure.Closed,membership,membership,(names τ i j).mp v]
  | merge _ _ u w => exact ⟨u v.1,w v.2⟩
  | stretchBy _ _ u => exact u v

theorem lift_respects (x : Fold.Similar β γ) (v : respects (Recording.label τ) β) :
    respects (Recording.label τ) γ := by
  have f (k : X) := x.edge (closed v k)
  clear x v
  induction γ with
  | void => trivial
  | pair i j =>
    apply (names τ _ _).mpr
    exact (membership τ _ i).mp ((f (τ.name j)).mpr ((membership τ _ _).mpr rfl))
  | merge _ _ t w => exact ⟨t (fun k => (f k).1),w (fun k => (f k).2)⟩
  | stretchBy _ _ t => exact t f

theorem order (τ : Reprice.Task X n) (k : X) (i : Fin n) :
    i ∈ [τ.fst k,τ.snd k] ↔ i ∈ ({τ.fst k,τ.snd k} : Set (Fin n)) := by simp

theorem pair_slips (e : Fold.Ledger xs β π p σ T A₀) (r : respects (Recording.label τ) β) :
    Partners (peer τ) (twos xs) := by
  intro b u
  have h := (e.under _ (List.mem_filter.mp u).1).1
  have m := e.complete_pair u (closed r (τ.name b.center)) (order τ _) h
    ((membership τ _ _).mpr rfl)
  rw [m]
  rcases τ.pairs b.center rfl with v|v
  · rw [v,peer_first,peer_second,Reprice.Task.left]
    exact ⟨rfl,τ.diff _,rfl⟩
  rw [v,peer_second,peer_first,Reprice.Task.right]
  exact ⟨Set.pair_comm ..,(τ.diff _).symm,rfl⟩

theorem tolls (e : Fold.Ledger xs β π p σ T A₀) (r : respects (Recording.label τ) β)
    (t : Tolls τ π) : Tolls τ (posted xs π) :=
  fun k => (e.pair_sum (closed r k) (order τ k) (τ.diff k)).trans (t k)

/-! The two stored coefficients on each surviving row describe the exact product of inverse shears from stripped two-axis parts. -/
section
open Retie

def byPair (μ : Fin n → Fin n) (u : Fin n → F × F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => (u i).1 * axis F i j + (u i).2 * axis F (μ i) j

theorem byPair_id (μ : Fin n → Fin n) : byPair μ (fun _ => ((1:F),0)) = 1 := by
  ext i j
  simp [byPair,axis,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem within (τ : Reprice.Task X n) (u : Fin n → F × F) :
    Internal (Recording.label τ) (byPair (peer τ) u) := by
  intro i j b
  by_cases l : i = j
  · rw [l]
  by_cases d : peer τ i = j
  · exact (partners τ i).trans (congrArg _ d)
  exact (b (by simp [byPair,axis,Ne.symm l,Ne.symm d])).elim

theorem drop (e : b₀.values b₀.center = 1) (d : b₀.domain = {b₀.center,μ b₀.center})
    (m : b₀.center ≠ μ b₀.center) (t : μ (μ b₀.center) = b₀.center)
    (small : ∀ i ∉ b₀.domain, b₀.values i = 0) (u : Fin n → F × F) :
    byPair μ (mix μ b₀ u) =
      changeAt b₀.center (-offset b₀.center b₀.values) * byPair μ u := by
  ext i j
  change _ = (changeAt _ _ *ᵥ (fun k => byPair μ u k j)) i
  rw [change_vector]
  by_cases a : i = μ b₀.center
  · subst i
    simp only [byPair,Matrix.of_apply,mix,ite_true,Fold.changed,t,Pi.neg_apply,offset,
      axis,Pi.single_eq_of_ne m,sub_zero]
    ring
  simp [byPair,mix,a,offset_else e d small a]

theorem dual_comp (M N : (Fin n → F) →ₗ[F] (Fin n → F)) :
    dual (M.comp N) = dual N * dual M := by
  rw [dual,dual,dual,LinearMap.toMatrix'_comp,Matrix.transpose_mul]

theorem dual_change (s : Fin n) (v : Fin n → F) :
    dual (rebase s v) = changeAt s (offset s v) := by
  ext i j
  rw [dual_coefficient,rebase_axis,changeAt,Matrix.add_apply,Matrix.vecMulVec_apply]
  simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]

/-! The no-contact lifts on a two-axis part change only the raw coordinates. Their computed inverse is a two-entry linear map per axis and works in every characteristic. -/
theorem inverse (e : PairProduct xs E) (g : Partners μ xs) :
    Wedge.Spin E ∧ E 1 = 1 ∧
      dual (mat E) * byPair μ (totalMix μ xs) = 1 := by
  induction e with
  | nil =>
    refine ⟨fun z => ⟨z,fun _ => rfl⟩,rfl,?_⟩
    rw [totalMix,List.foldr_nil,byPair_id,Matrix.mul_one]
    ext i j
    rw [dual_coefficient]
    change ((vac (1:Ext F (Fin n → F)))⁻¹ • firstVec (gen F (axis F i))) j = _
    rw [map_one,inv_one,one_smul,first_atom]
    simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]
  | @step a xs A B b h _ _ t z ih =>
    obtain ⟨r,m,u⟩ := g a (List.mem_cons_self ..)
    obtain ⟨v,k,f⟩ := ih (fun y w => g y (List.mem_cons_of_mem a w))
    refine ⟨v.chain (lift_spin _ _ _ _),?_,?_⟩
    · rw [LinearEquiv.trans_apply,k,Fold.vacuous z h,map_one]
    rw [unit_mat v k,lift_mat,dual_comp]
    change dual (mat B) * dual (rebase a.center a.values) *
      byPair μ (mix μ a (totalMix μ xs)) = 1
    rw [dual_change,drop h r m u t,Matrix.mul_assoc,← Matrix.mul_assoc (changeAt _ _),
      change_comp _ _ (by simp [column_off h]),add_neg_cancel,change_zero,Matrix.one_mul,f]

def relabel (W : (Fin n → F) →ₗ[F] (Fin n → F)) (G : Matrix (Fin n) (Fin n) F) :=
  W.comp (Matrix.toLin' Gᵀ)

theorem new_map (e : PairProduct xs E) (g : Partners μ xs)
    (l : A₀ = E.trans B) (w : mat A₀ = M) :
    mat B = relabel M (byPair μ (totalMix μ xs)) := by
  obtain ⟨v,k,f⟩ := inverse e g
  rw [← w,l,unit_mat v k]
  apply LinearMap.ext
  intro x
  simp only [relabel,LinearMap.comp_apply,Matrix.toLin'_apply]
  rw [← dual_apply (mat E),Matrix.mulVec_mulVec,← Matrix.transpose_mul,mul_eq_one_comm.mp f,
    Matrix.transpose_one,Matrix.one_mulVec]

theorem relabel_chart (G C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Uncut.change C (relabel M G) = transport G (Uncut.change C M) := by
  have h : Pulls (dual M) (Matrix.toLin' Gᵀ) (relabel M G) := fun v => dual_apply _ _
  have w : Uncut.change C M = transport (dual M) C := by
    have q : Matrix.toLin' (dual M)ᵀ = M := LinearMap.ext (dual_apply M)
    rw [← transport_change,q]
  rw [w,← h.change,transport_change]

end

/-! Moving the lengths of two-coordinate intervals to the represented leaf charges can never increase the joint per-axis budget. -/
def travel (i : Fin n) (xs : List (Slip F (Fin n))) : ℤ :=
  (xs.map fun a => if i ∈ a.domain then a.width else 0).sum

theorem above (g : Fold.Ledger xs β π p σ T A₀) (b : b₀ ∈ xs) : 0 < b₀.width := by
  induction g with
  | void | pair => simp at b
  | merge _ _ _ _ _ v w => exact (List.mem_append.mp b).elim w v
  | raise _ h _ _ _ _ _ _ _ t =>
    rcases List.mem_cons.mp b with rfl|r
    · exact h
    exact t r
  | adjust _ _ _ t => exact t b

theorem indicated (r : Fold.Read (orderTag n κ) 0 xs)
    (positive : ∀ b ∈ xs, 0 < b.width) (i : Fin n) :
    (partialSpan κ i.val xs.length:ℤ) = travel i xs := by
  induction xs with
  | nil => simp [partialSpan,travel]
  | cons a xs ih =>
    rw [Fold.Read,Nat.zero_add,Reduce.has_note] at r
    have h := positive a (List.mem_cons_self ..)
    have x := ih r.2 (fun b y => positive b (List.mem_cons_of_mem _ y))
    rw [List.length_cons,partialSpan,sum_range_succ,Nat.cast_add]
    change (partialSpan κ i.val xs.length:ℤ) + ((if (Reduce.fetch κ xs.length).1.2.2.2.2 i.val
      then (Reduce.fetch κ xs.length).1.2.2.2.1.toNat else 0 : ℕ):ℤ) = _
    rw [x,if_congr (r.1.2.area i) rfl rfl,r.1.2.time,Nat.cast_ite,Int.toNat_of_nonneg h.le]
    simp [travel,add_comm]

theorem recorded (u : Reduce.Stack n κ xs) (g : Fold.Ledger xs β π p σ T A₀)
    (i : Fin n) : (spanAt κ i.val:ℤ) = travel i xs := by
  rw [spanAt,u.1]
  exact indicated u.2 (fun _ h => above g h) i

theorem minus (positive : ∀ b ∈ xs, 0 < b.width) (i : Fin n) :
    |changeBy (twos xs) i| + travel i (broad xs) ≤ travel i xs := by
  induction xs with
  | nil => simp [changeBy,twos,broad,travel]
  | cons a xs ih =>
    have e := ih (fun _ b => positive _ (List.mem_cons_of_mem _ b))
    have h := positive a (List.mem_cons_self ..)
    have d : travel i (a::xs) = (if i ∈ a.domain then a.width else 0) + travel i xs := by
      simp [travel]
    rw [d]
    cases k : tiny a
    · simp only [twos,broad,List.filter_cons,k,Bool.false_eq_true,ite_false,
        Bool.not_false,ite_true] at e ⊢
      simp only [travel,List.map_cons,List.sum_cons] at e ⊢
      omega
    have u : |partFee i a| ≤ if i ∈ a.domain then a.width else 0 := by
      unfold partFee
      split_ifs <;> simp [abs_of_pos h]
    have b : changeBy (twos (a::xs)) i = partFee i a + changeBy (twos xs) i := by
      simp [twos,k,changeBy]
    have c : broad (a::xs) = broad xs := by simp [broad,k]
    rw [b,c]
    have y := abs_add_le (partFee i a) (changeBy (twos xs) i)
    omega

theorem spent {κ' : Replace.Packet F} (u : Reduce.Stack n κ xs) (g : Fold.Ledger xs β π p σ T A₀)
    (v : Reduce.Stack n κ' (broad xs))
    (f : Fold.Ledger (broad xs) γ (posted xs π) p σ T B) (i : Fin n) :
    |posted xs π i - π i| + (spanAt κ' i.val:ℤ) ≤ (spanAt κ i.val:ℤ) := by
  rw [posted,add_sub_cancel_left,recorded v f,recorded u g]
  exact minus (fun _ h => above g h) i

/-! Accounting for the pairwise basis change, together with the numerical tape produced by the sparse two-coordinate pass. -/
structure PairMap (τ : Reprice.Task X n) (G : Matrix (Fin n) (Fin n) F) : Prop where
  unit : IsUnit G
  local_pair : Internal (Recording.label τ) G

theorem PairMap.one (τ : Reprice.Task X n) :
    PairMap τ (1 : Matrix (Fin n) (Fin n) F) := ⟨isUnit_one,internal_id _⟩

theorem PairMap.comp (u : PairMap τ G) (v : PairMap τ D) : PairMap τ (G*D) :=
  ⟨u.unit.mul v.unit,u.local_pair.comp v.local_pair⟩

theorem matrix_ok (e : PairProduct xs E) (g : Partners (peer τ) xs) :
    PairMap τ (byPair (peer τ) (totalMix (peer τ) xs)) := by
  obtain ⟨_,_,b⟩ := inverse e g
  exact ⟨⟨⟨_,_,mul_eq_one_comm.mp b,b⟩,rfl⟩,within τ _⟩

def trim (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) :=
  Reduce.Peel.finish n (Reduce.pack n κ) fees

def axesMap (τ : Reprice.Task X n) (mp : Mem (ℕ × F × F)) :=
  byPair (peer τ) (fun i => (mp i.val).2)

def rawFee (n : ℕ) (fees : Mem ℤ) := fun i : Fin n => fees i.val

theorem read_mix (h : Reduce.Peel.Good (peer τ) (totalMix (peer τ) xs) mp) :
    axesMap τ mp = byPair (peer τ) (totalMix (peer τ) xs) := by
  rw [axesMap,show (fun i : Fin n => (mp i.val).2) = _ from funext fun i => (h i).1]

structure Trimmed (τ : Reprice.Task X n) (κ : Replace.Packet F) (β : Spin.Structure (Fin n))
    (π p σ : Fin n → ℤ) (J C : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (z : Reduce.Peel.State F) (γ : Spin.Structure (Fin n)) :
    Prop where
  shape : Fold.ByOwner.Compatible β γ
  trace : Reduce.Peel.Trace n κ z.1
  pair : PairMap τ (axesMap τ z.2.1)
  costs : Tolls τ (rawFee n z.2.2)
  book : Footprint false z.1 γ (Recording.label τ) (rawFee n z.2.2) p σ
    (transport (axesMap τ z.2.1) J) C (relabel M (axesMap τ z.2.1))
  spent : ∀ i : Fin n, |rawFee n z.2.2 i - π i| + (spanAt z.1 i.val:ℤ) ≤ (spanAt κ i.val:ℤ)

/-! The contact matrix returned by removing the two-axis factors is a congruence by the same local maps used for single columns. -/
theorem cut (a : Slip F (Fin n)) (v : Alt C) :
    cutEntry a C = transport (changeAt a.center (-offset a.center a.values)) C := by
  ext i j
  rw [change_contact,cutEntry,Matrix.of_apply,v.diagonal]
  simp only [Pi.neg_apply]
  ring

theorem cuts (e : PairProduct xs E) (g : Partners μ xs) (v : Alt C) :
    cutMatrix xs C = transport (byPair μ (totalMix μ xs)) C := by
  induction e with
  | nil => rw [totalMix,List.foldr_nil,byPair_id,transport_one];rfl
  | @step a xs A B _ h _ _ t _ ih =>
    obtain ⟨r,m,u⟩ := g a (List.mem_cons_self ..)
    change cutEntry a (cutMatrix xs C) = transport (byPair μ (mix μ a (totalMix μ xs))) C
    rw [ih (fun y w => g y (List.mem_cons_of_mem a w)),cut _ (transport_alt _ v),
      transport_comp,drop h r m u t]

theorem raw_cut (e : PairProduct xs E) (g : Partners μ xs)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    transport (byPair μ (totalMix μ xs)) (physical (form (E.trans B))) =
      physical (form B) :=
  (cuts e g (Form.table_alt _ _)).symm.trans (e.cuts B)

/-! The compressed postorder and the two-axis transformation generated by the peeling pass satisfy the full unrestricted chart identity. -/
set_option maxHeartbeats 1300000 in
theorem trimmed (e : Footprint r κ β (Recording.label τ) π p σ J C M)
    (odd : ∀ i, σ i % 2 = 1) (fee : ∀ i, π i = fees i.val) (t : Tolls τ π) :
    ∃ γ, Trimmed τ κ β π p σ J C M (trim n κ fees) γ := by
  obtain ⟨T,A₀,H,h,w,l,b,x,y⟩ := e.saved
  obtain ⟨xs,k,_,u,α,Q,v,m,_⟩ := Fold.ByOwner.forest h odd
  obtain ⟨γ,B,E,a,g,r,s⟩ := Fold.ByOwner.strip v odd
  have old := e.size.trans k.symm
  have z := Reduce.stack u old
  have p₀ := lift_respects m.toSimilar e.pairs
  have d := pair_slips v p₀
  let R := trim n κ fees
  have f : Reduce.Peel.Gathers (peer τ) (Fold.fold xs) π R :=
    Reduce.Peel.gather z d (fun i => (fee i).symm)
  have c : rawFee n R.2.2 = posted (Fold.fold xs) π := funext f.2.2
  have m₀ := m.trans a
  have b₀ := read_mix f.2.1
  have t₀ : mat B = relabel M (axesMap τ R.2.1) := by
    rw [b₀];exact new_map r d s w
  refine ⟨γ,m₀,⟨xs,⟨old,u⟩,f.1⟩,?_,?_,?_,?_⟩
  · rw [b₀];exact matrix_ok r d
  · rw [c];exact tolls v p₀ t
  · rw [c]
    refine ⟨m₀.zone.trans e.full,lift_respects m₀.toSimilar e.pairs,f.1.1.trans g.length,
      ?_,Q,B,H,g.kept f.1.2,t₀,l,fun i j v => b _ _ (m₀.cross v),
      fun i j v => x _ _ (mt (fun z => m₀.back z) v),?_⟩
    · rw [relabel_chart,e.chart]
    have u₀ : physical (forestForm H B) = transport (axesMap τ R.2.1) J := by
      rw [b₀,← y,s]
      exact (raw_cut r d (B.trans (pairing H))).symm
    exact u₀
  rw [c]
  intro i
  exact (spent z v f.1 g i).trans (Int.ofNat_le.mpr (Reduce.Peel.BySpan.packed _ _ _))

end NR53.Repair.Actual.Gauge
