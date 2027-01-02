import NR53.RefillState

/-! The record at a raising node stores precisely the admissible local form, the change of basis and the child pointers needed when the node is opened. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader

def layer (x : File F) (o : ℕ) (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n))
    (p : Fin n → ℤ) (j : Fin n) (v : Fin n → F) (A : Form F (Fin n → F)) : Plate F n :=
  ⟨f,offset j v,Spin.physical A,A.table_alt _,x.pile n o,p,G⟩

theorem layer_lift : (layer x o f G p j v A).lift j = rebase j v := by
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  change Plate.lift _ _ (axis F i) = rebase _ _ (axis F i)
  rw [Plate.axis_at,rebase_axis]
  rfl

theorem layer_read :
    (layer x o f G p j v A).expose j = Spin.single j v A := by
  funext z
  rw [Plate.expose,layer_lift]
  change Wedge.push _ ((matrixForm (A.table_alt (axis F))).C z) = _
  rw [matrix_read]
  rfl

theorem correct_side (a : Wedge.Legal p s A) (off : ∀ i ∉ L, A.val (axis F i) = 0)
    (c : ∀ i ∈ L, s i = t i) : Wedge.Legal p t A := by
  intro i k e
  have y : i ∈ L := by
    by_contra u
    rw [off _ u,LinearMap.zero_apply] at e
    contradiction
  have z : k ∈ L := by
    by_contra u
    rw [Form.skew,off _ u,LinearMap.zero_apply,neg_zero] at e
    contradiction
  rw [← c _ y,← c _ z]
  exact a _ _ e

theorem Tops.points (t : Tops x C root π p o α B P₀ f G)
    (e : (tag x n).Known o α.zone π p s l j v A₀)
    (r : StoredAt n x.rows x.blocks o α.zone A) (a : Wedge.Legal p (tones n x.rows) A) :
    (layer x o f G p j v A).Points (x.pile n (o+1)) α.zone := by
  have y (i) (m : i ∈ α.zone) := filled e m (t.live m).head
  constructor
  · intro i w
    rw [y _ w]
    exact Nat.succ_pos _
  · intro i w
    rw [y _ w]
    exact Pile.previous _ _ _ _ _ _
  · intro i w
    rw [y _ w,Pile.top_add]
    rfl
  · intro i w
    rw [y _ w,Pile.top_add]
    rfl
  · intro i w k z
    rw [y _ w,Pile.top_add]
    exact r.get a (y:=x.data o) rfl rfl w z

theorem Tops.inside (t : Tops x C root π p o α B P₀ f G)
    (e : j ∈ α.zone) (h : v j = 1) (allow : Allowed p s j v)
    (c : ∀ i ∈ α.zone, s i = tones n x.rows i) (a : Wedge.Legal p (tones n x.rows) A)
    (b : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    (layer x o f G p j v A).Inside (tones n x.rows) j α.zone (Spin.installed P₀ p A j v) := by
  refine ⟨t.split.inside,fun k w => t.split.closed w,?_,?_,?_,?_,?_⟩
  · change offset j v j = 0
    simp [offset,axis,h]
  · intro i y d
    rw [← c i y,← c j e]
    exact allow.coeff i d
  · exact fun i u k w h => b _ _ ((t.split.same _ u _ w).mp h)
  · exact fun i _ k _ h => a i k h
  rw [layer_read]
  intro w z
  apply (Spin.installed_raw (p:=p) (P₀:=P₀) (A:=A) (j:=j) (v:=v) w z).trans
  apply exists_congr
  intro y
  exact and_congr (t.raw w y) Iff.rfl

/-! Preservation of the signed input prices and small column components when a frame is pushed on every affected stack. -/
theorem Tops.nextPast (t : Tops x C root π p o α B P₀ f G)
    (e : (tag x n).Known o α.zone π p s l j v A₀) (h : 0 < l) :
    Past (x.pile n (o+1)) π (stretch p j l) j α.zone := by
  intro i m
  have a : stretch p j l i = p i - adjust i.val j.val l.toNat := by
    by_cases b : i = j
    · simp [b,stretch,adjust,Int.toNat_of_nonneg h.le]
    simp [stretch,adjust,Int.toNat_of_nonneg h.le,show i.val ≠ j.val from fun v => b (Fin.ext v),Ne.symm b]
  rw [filled e m (t.live m).head,a,original_add]
  exact ⟨(t.past m).1.add (by omega) _ _ _ _,(t.past m).2⟩

theorem Tops.nextThin (t : Tops x C root π p o α B P₀ f G)
    (d : Plate F n) (a : d.pin = f) (u : d.old = x.pile n o)
    (w : d.Points h α.zone) (v : Phys.binary (rowBits n x.rows) α.zone) :
    ThinPile (rowBits n x.rows) h α.zone := by
  apply ThinPile.node v w.exists_at
  intro k m
  obtain ⟨i,g,z⟩ := m
  have step (i) (b : i ∈ α.zone) : (Pile.top (h i)).2.1 = (f i).val := by
    rw [w.head i b,a]
  rw [step _ g] at z
  have r : k ∈ centers f α.zone := (Fin.ext z : f i = k) ▸ t.split.inside _ g
  have y : childAt h α.zone k = Reader.part f k := by
    ext i
    constructor
    · rintro ⟨m,r⟩
      exact Fin.ext ((step i m).symm.trans r)
    intro l
    have g := t.split.closed r l
    exact ⟨g,(step _ g).trans (congrArg Fin.val l)⟩
  rw [y]
  apply (t.part _ r).thin.change
  intro i q
  have k := w.from_old i (t.split.closed r q)
  rw [u] at k
  exact .inr k

theorem short_node (b : Spin.Built r α π p s P₀ A₀)
    (c : ∀ i ∈ α.zone, s i = tones n d i) (u : j ∈ α.zone)
    (z : Realizes (stretch p j l) s (Spin.installed P₀ p A j v) (stars F j α.zone)) :
    Phys.binary (rowBits n d) α.zone := by
  intro w
  have q (i) (e : i ∈ α.zone) : s i = -1 := by
    rw [c _ e]
    simp [tones,signs,w i e]
  obtain ⟨k,m,f⟩ := b.other u
  exact ⟨k,j,fun _ e => Spin.only_pair (b.column_node q u z) m u f e⟩

theorem even_node {h : v j = 1} (b : Spin.Built r (.stretchBy l α) π (stretch p j l) s
    (Spin.installed P₀ p A j v) (A₀.trans (Spin.liftAt A j v h)))
    (c : α.EvenFees π) (m : i ∈ α.zone)
    (z : Realizes (stretch p j l) s (Spin.installed P₀ p A j v) (stars F j α.zone)) :
    stretch p j l i % 2 = stretch p j l j % 2 := by
  have a := Spin.EvenCost.same (b.parity c) z m
  simp only [stretch,↓reduceIte]
  split <;> omega

theorem with_tones (c : ∀ i ∈ L, s i = t i) (y : Located P₀ L)
    (w : Realizes p s P₀ (stars F j L)) : Realizes p t P₀ (stars F j L) := by
  have h : Spin.ValidAt L P₀ p s := ⟨⟨w.empty,w.bound,rfl⟩,y⟩
  exact ⟨w.empty,(h.reassign (fun i z => ⟨rfl,c i z⟩)).sound.bound,w.span⟩

/-! The empty forest needs no writes. A whole nonempty part is represented by its one exposed pivot. -/
theorem empty (x : File F) (C : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (π p : Fin n → ℤ) (o : ℕ) :
    ∃ f G, Tops x C root π p o .void (LinearEquiv.refl _ _) (Spin.neutral F (Fin n)) f G := by
  let G := fun _ : Fin n => Spin.neutral F (Fin n)
  refine ⟨id,G,⟨fun _ h => h.elim,fun _ _ => rfl,fun _ h => h.elim⟩,?_,?_,fun _ h => h.1.elim⟩
  · intro _ _ _ a _ w z
    rw [show a = 1 from w.2.2.1,one_mul,mul_one]
  convert blankJoin G using 2
  ext
  simp [centers,Spin.Structure.zone]

theorem Branch.single (t : Branch x C root π p o B j α.zone P₀)
    (same : ∀ i ∈ α.zone, ∀ k ∈ α.zone, α.together i k) :
    ∃ f G, Tops x C root π p o α B P₀ f G := by
  let f := paste α.zone (fun _ => j) id
  have z := t.shelf.held
  have a (i) (h : i ∈ α.zone) : f i = j := paste_left h
  have b (i) (h : i ∉ α.zone) : f i = i := ite_eq_right h
  have r : centers f α.zone = {j} := by
    ext i
    exact ⟨fun v => v.2.symm.trans (a _ v.1),by rintro rfl;exact ⟨z,a _ z⟩⟩
  have q : part f j = α.zone := by
    ext i
    refine ⟨fun v => ?_,a i⟩
    by_contra y
    exact y (((b i y).symm.trans (show f i = j from v)).symm ▸ z)
  have m := t.shelf.real (odd _ _)
  refine ⟨f,fun _ => P₀,⟨?_,b,?_⟩,?_,?_,?_⟩
  · intro i h
    rw [r,a _ h]
    exact Set.mem_singleton _
  · intro i h k u
    exact iff_of_true ((a _ h).trans (a _ u).symm) (same _ h _ u)
  · intro _ _ _ _ _ w
    exact (m.bound w).1.central (odd _ _) (m.bound w).2
  · rw [r]
    exact loneJoin m.empty j
  rw [r]
  rintro _ rfl
  rw [q]
  exact t

/-! Raising an entire subtree creates one new representative and one frame per member. Every exposed output family remains valid at all positive lengths. -/
section
open Spin

set_option maxHeartbeats 600000 in
theorem Tops.push {h : v j = 1} (t : Tops x C root π p o α A₀ P₀ f G)
    (child : Built r α π p s P₀ A₀)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Wedge.Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s (installed P₀ p A j v) (stars F j α.zone))
    (entry : (tag x n).Known o α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (data : StoredAt n x.rows x.blocks o α.zone A)
    (c : ∀ i ∈ α.zone, s i = tones n x.rows i) (even : α.EvenFees π)
    (fits : FitsInside (.stretchBy l α) (A₀.trans (liftAt A j v h)) C) :
    ∃ f G, Tops x C root π (stretch p j l) (o+1) (.stretchBy l α) (A₀.trans (liftAt A j v h))
      (installed P₀ p A j v) f G := by
  apply Branch.single (j:=j) (α:=.stretchBy l α) _ (fun _ y _ z => ⟨y,z⟩)
  have b := Built.raise (h:=h) child pos held allow legal off small range all
  have r := correct_side legal off c
  have w := t.points entry data r
  have y := t.inside held h allow c r cross
  have len (i) (e : i ∈ α.zone) : (x.pile n (o+1) i).1 = l.toNat := by
    rw [filled entry e (t.live e).head]
    rfl
  refine ⟨fun _ a => raised entry a (t.live a).price,t.nextPast entry pos,
    fun _ a => even_node b even a (all _ pos),?_,?_,
    t.nextThin _ rfl rfl w (short_node child c held (all _ pos))⟩
  · refine .high held (child.other held) (by omega) len ?_ w y
      (fun k a => (t.part k a).shelf) b.good.located ?_
    · intro i _
      rw [Int.toNat_of_nonneg pos.le]
      rfl
    intro u e
    exact with_tones c b.good.located (all u (by omega))
  · refine .node (v:=fun i => mat A₀ (axis F i)) held y.child y.subset w
      (fun k a => (t.part k a).tree) ?_ ?_
    · intro i z k a n
      exact at_raise child fits z a (fun h => n ((t.split.same i z k a).mpr h))
    intro i _
    rw [unit_mat child.operator child.confined.one,LinearMap.comp_apply,lift_mat,layer_lift]
    rfl

end

/-! A pair with no positive ancestors has its input price and label and an empty history. The condition on the initial form is derived from the encoded operator. -/
theorem flip_signs (z : j ∈ L) (e : ∀ i ∈ L, s i = t i) :
    leaf F p s j L = leaf F p t j L := by
  funext w b x y
  apply propext
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  apply and_congr_right
  intro u
  rw [e _ u,e _ z]

theorem at_pair (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set (Fin n)), π k = p k)
    (clean : (tag x n).Fresh o {j,i}) (paint : ∀ k ∈ ({j,i} : Set (Fin n)), s k = tones n x.rows k)
    (base : ∀ k ∈ ({j,i} : Set (Fin n)), π k = x.table.2 k.val)
    (bin : Binary root) (label : ∀ k, x.root k.val = (root k).val)
    (a : root j = j ∧ root i = j) (even : (π i + π j) % 2 = 0)
    (fits : Spin.FitsInside (.pair j i) (LinearEquiv.refl F _) C) :
    ∃ f G, Tops x C root π p o (.pair j i) (LinearEquiv.refl _ _) (leaf F p s j {j,i}) f G := by
  apply Branch.single (α:=.pair j i) (j:=j) _ (fun _ h _ u => ⟨h,u⟩)
  have first : j ∈ ({j,i} : Set (Fin n)) := .inl rfl
  have next : i ∈ ({j,i} : Set (Fin n)) := .inr rfl
  have pair (k) : k ∈ ({j,i} : Set (Fin n)) ↔ root k = root j := by
    constructor
    · rintro (rfl|rfl)
      · rfl
      exact a.2.trans a.1.symm
    intro w
    exact or_iff_not_imp_left.mpr (fun g => bin k j i w (a.2.trans a.1.symm) g ne)
  have z (k) (e : k ∈ ({j,i} : Set (Fin n))) : x.pile n o k = blankPile F := by
    rw [File.pile,before clean e]
    rfl
  refine ⟨?_,?_,?_,.flat first ⟨i,next,ne⟩ (fun k h => by rw [z _ h]; rfl) (flip_signs first paint),
    .leaf first pair (fun k h => by rw [z _ h]; rfl) ?_ ?_,
    .leaf (fun _ => ⟨j,i,fun _ h => h⟩) (fun k h => by rw [z _ h]; rfl)⟩
  · intro k e
    constructor
    · rw [before clean e,File.seed,label k,(pair _).mp e,a.1]
    rw [File.price,before clean e]
    exact (base k e).symm.trans (v _ e)
  · intro k e
    rw [z _ e]
    have d : TrueDepth (blankPile F) := ⟨Iff.rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨d,by rw [original_base d rfl,v _ e]⟩
  · intro k e
    rcases (show k = j ∨ k = i from e) with rfl|rfl
    · rfl
    rw [← v _ first,← v _ next]
    omega
  · intro k e y g
    rw [← fits k y ⟨e,g⟩]
    exact (Spin.confined_id F ∅).off (by simp) _
  · exact fun _ _ => (Spin.confined_id F ∅).axis (by simp)

/-! Combination of two disjoint postorder intervals. No axis already completed in the left interval is changed by a write in the right one. -/
set_option maxHeartbeats 500000 in
theorem Tops.merge (u : Tops x C root π p o α A₀ P₀ f G)
    (v : Tops x C root π p m β A₁ P₁ g T) (d : Disjoint α.zone β.zone)
    (l : Spin.Built r α π p s P₀ A₀) (t : Spin.Built r β π p s P₁ A₁)
    (w : (tag x n).Span o m β.zone) (a : o ≤ m) :
    ∃ f G, Tops x C root π p m (.merge α β) (A₀.trans A₁) (Spin.combine P₀ P₁) f G := by
  let R := paste α.zone G T
  have c : Central R := by
    intro i w b x y e
    unfold R paste at e
    split at e
    · exact u.central e
    · exact v.central e
  have split := u.split.join v.split d
  refine ⟨_,R,split,c,?_,?_⟩
  · rw [Spin.Structure.zone,centers_paste d]
    have y : Disjoint (centers f α.zone) (centers g β.zone) :=
      d.mono (fun _ b => b.1) (fun _ b => b.1)
    have b := splice R y c
    have e : Join R (centers f α.zone) = Join G (centers f α.zone) :=
      replaceJoin (fun _ z => paste_left z.1)
    have e' : Join R (centers g β.zone) = Join T (centers g β.zone) :=
      replaceJoin (fun _ z => paste_right d z.1)
    rw [e,e'] at b
    exact fun _ _ => (u.raw.combine v.raw _ _).trans (b _ _)
  rw [Spin.Structure.zone,centers_paste d]
  rintro k (b|b)
  · have stay : ∀ i k, (Spin.Structure.merge α β).together i k → k ∈ α.zone → i ∈ α.zone := by
      rintro i k (z|z) y
      · exact (Spin.Structure.member z).1
      exact (Set.disjoint_left.mp d y (Spin.Structure.member z).2).elim
    rw [u.split.part_eq split Set.subset_union_left stay (fun _ z => paste_left z) b,
      show R k = G k from paste_left b.1]
    apply (u.part _ b).change (fun _ _ => rfl) (fun _ _ => rfl)
    · exact fun _ z => (after w a (Set.disjoint_left.mp d (u.split.closed b z))).symm
    exact fun _ z => (l.confined.rest d t.confined (u.split.closed b z)).symm
  have stay : ∀ i k, (Spin.Structure.merge α β).together i k → k ∈ β.zone → i ∈ β.zone := by
    rintro i k (z|z) y
    · exact (Set.disjoint_left.mp d.symm y (Spin.Structure.member z).2).elim
    exact (Spin.Structure.member z).1
  rw [v.split.part_eq split Set.subset_union_right stay (fun _ z => paste_right d z) b,
    show R k = T k from paste_right d b.1]
  apply (v.part _ b).change (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  intro i z
  rw [Spin.unit_mat l.operator l.confined.one,LinearMap.comp_apply,
    l.confined.axis (Set.disjoint_left.mp d.symm (v.split.closed b z))]

/-! Rebuild the entire forest by induction on the recorded calculation. The index is the actual length of the prefix processed by the scan. -/
section
open Spin

set_option maxHeartbeats 500000 in
theorem placed (q : Orders x r o α π p s P₀ A₀)
    (bin : Binary root) (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (fun j i => root j = j ∧ root i = j))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α A₀ C) :
    ∃ f G, Tops x C root π p (o+α.nodes) α A₀ P₀ f G := by
  induction q with
  | void => exact empty _ _ _ _ _ _
  | pair d v _ => exact at_pair d v clean paint base bin label a even fits
  | merge c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    obtain ⟨f,G,v⟩ := h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l
    obtain ⟨b,H,z⟩ := k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.merge z w g u d.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    obtain ⟨f,G,v⟩ := ih a even base paint clean (fits.down d cross)
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.push d pos held allow legal off cross small range all entry data paint even fits
  | adjust _ _ y v =>
    obtain ⟨f,G,k⟩ := v a (even.congr (fun _ q => (y _ q).1.symm))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.trans (paint _ q))
      clean fits
    exact ⟨_,_,k.change y⟩

theorem complete (q : Orders x r 0 α π p s P₀ A₀)
    (bin : Binary root) (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (fun j i => root j = j ∧ root i = j))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (num : x.count = α.nodes) (blank : Blank α H) :
    ∃ f G, Tops x (Spin.physical (forestForm H A₀)) root π p x.count α A₀ P₀ f G := by
  rw [num,← Nat.zero_add α.nodes]
  exact placed q bin label a even base paint (by intro i h; omega)
    (FitsInside.surface q.kept.taped.built blank)

end

end NR53.Branched.Refill
