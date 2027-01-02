import NR53.RestitchState
import NR53.RestitchFavor
import NR53.RestitchBands

/-! The strict majority has strictly more axes than every disjoint sibling. Within a child the updated permutation preserves all comparisons. At the chosen pivot this yields the contact priority test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}

section
open Spin
open Front.Look Phys.Bands
variable {ρ : ℕ → Fin n → ℕ} {base : Mem ℕ}
namespace Station
variable (e : Station x a tip root o α q P₀ f Q)
  (w : (Refill.tag x n).Known o α.zone π q s l j v B)
  (d : Ordering x n ρ) (z : Respects α.zone (ρ (o+1)) base)

section

include e
theorem outside_size (c : k ∈ centers f α.zone)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard)
    (h : i ∈ α.zone) (r : i ∉ Reader.part f k) :
    extent x n i o < (Reader.part f k).ncard ∧ 2*extent x n i o ≤ α.zone.ncard := by
  have b := e.split.inside i h
  have a : Disjoint (Reader.part f k) (Reader.part f (f i)) := by
    apply Set.disjoint_left.mpr
    intro y m z
    exact r ((show f y = f i from z).symm.trans m)
  have t : Reader.part f k ∪ Reader.part f (f i) ⊆ α.zone :=
    Set.union_subset (fun _ y => e.split.closed c y) (fun _ y => e.split.closed b y)
  have l := Set.ncard_mono t
  rw [Set.ncard_union_eq a] at l
  rw [(e.part _ b).mass i rfl]
  omega

include w
theorem stays_late (c : k ∈ centers f α.zone) (r : i ∈ Reader.part f k) :
    LateAt x n o i ↔ α.zone.ncard < 2*(Reader.part f k).ncard := by
  have h : Selected x n o i := (w.area i).mpr (e.split.closed c r)
  have t : {k | Selected x n o k} = α.zone := Set.ext w.area
  rw [LateAt,and_iff_right h,t,(e.part _ c).mass _ r]

include d z
theorem relative (c : k ∈ centers f α.zone) :
    Respects (Reader.part f k) (ρ o) base := by
  intro i hi l hl r
  exact z _ (e.split.closed c hi) _ (e.split.closed c hl)
    (d.same o w.valid i l ((e.stays_late w c hi).trans (e.stays_late w c hl).symm) r)

theorem late_child (c : k ∈ centers f α.zone)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard)
    (r : i ∈ Reader.part f k) {b : Fin n} (h : b ∈ α.zone)
    (l : base i.val ≤ base b.val) : b ∈ Reader.part f k := by
  by_contra y
  have e₀ := (e.outside_size c u h y).2
  have t : {k | Selected x n o k} = α.zone := Set.ext w.area
  have g : ¬LateAt x n o b := by
    intro m
    exact not_lt.mpr e₀ (t ▸ m.2)
  exact not_lt.mpr l (z b h i (e.split.closed c r)
    (d.later o w.valid b i g ((e.stays_late w c r).mpr u)))

theorem late_pivot (c : k ∈ centers f α.zone)
    (u : α.zone.ncard < 2*(Reader.part f k).ncard) (held : j ∈ α.zone)
    (r : i ∈ Reader.part f k) (a₀ : j ≠ i) (y : q j = q i) (nz : v i ≠ 0) :
    j ∈ Reader.part f k ∧ (k = j ∨ base i.val < base j.val) := by
  have h := e.split.closed c r
  have p : x.price n o i = x.price n o j := by rw [(e.live h).price,(e.live held).price,y]
  have t : x.vectors o i.val = v i :=
    (rectangle_in x.vectors w.valid i.isLt).symm.trans (congrFun w.row i)
  have g := d.best o w.valid j w.pin i ((w.area _).mpr h) p (t.trans_ne nz)
  have b : j ∈ Reader.part f k := by
    by_contra s
    exact (e.outside_size c u held s).1.not_ge ((e.part _ c).mass _ r ▸ g.1)
  refine ⟨b,?_⟩
  by_cases a₁ : favored x n j o
  · exact .inl (((e.part _ c).flag _ b).mp a₁).1.symm
  have l₀ := (g.2 (((e.part _ c).mass _ r).trans ((e.part _ c).mass _ b).symm)).2 a₁
  exact .inr (e.relative w d z c i r j b (lt_of_le_of_ne l₀
    (fun v => a₀ (d.inj _ w.valid.le v).symm)))

end

/-! An actual saved frame satisfies both of the old-branch tests. Reversing the positive length recovers exactly the formation prices and popping recovers every used cell of the child. -/
section

include e w
theorem saved {h : Fin n → Pile F} (i : Fin n) (a : i ∈ α.zone)
    (g : Pile.Same (x.pile n (o+1) i) (h i)) :
    (h i).1 = l.toNat ∧
    Pile.top (h i) = ((x.pile n o i).1,(f i).val,offset j v i,x.data o) ∧
    Pile.Same (x.pile n o i) (lower h i) := by
  rw [filled w a (e.live a).head] at g
  have p : 0 < (Pile.add (x.pile n o i) l.toNat (f i).val (offset j v i) (x.data o) i.val).2.1 :=
    Nat.zero_lt_succ _
  exact ⟨g.len.symm,(g.last p).symm.trans (Pile.top_add _ _ _ _ _ _),
    (Pile.previous _ _ _ _ _ _).trans (g.prev p)⟩

theorem certify (pos : 0 < l) (held : j ∈ α.zone) :
    Certified x (o+1) α.zone j (stretch q j l) := by
  intro ρ d _ base z p₀ h prices same pivot t
  have old (i) (r : i ∈ α.zone) : rewind p₀ h j i = q i := by
    simp only [Look.rewind,Wedge.stretch,prices i r,(e.saved w j held (same _ held)).1,
      Int.toNat_of_nonneg pos.le]
    split <;> ring
  have group (k) (c : k ∈ childAt h α.zone k) :
      k ∈ centers f α.zone ∧ childAt h α.zone k = Reader.part f k := by
    have a := c.2
    rw [(e.saved w k c.1 (same _ c.1)).2.1] at a
    have y : f k = k := Fin.ext a
    have g : k ∈ centers f α.zone := y ▸ e.split.inside _ c.1
    refine ⟨g,?_⟩
    ext i
    constructor
    · rintro ⟨r,b⟩
      rw [(e.saved w _ r (same _ r)).2.1] at b
      exact Fin.ext b
    intro u
    have b := e.split.closed g u
    refine ⟨b,?_⟩
    rw [(e.saved w i b (same _ b)).2.1]
    exact congrArg Fin.val u
  cases t with
  | zero => trivial
  | succ t =>
    intro _
    refine ⟨?_,?_⟩
    · intro k c large i r
      obtain ⟨g,b⟩ := group k c
      rw [b] at large r ⊢
      have a := e.split.closed g r
      refine ⟨fun _ _ => e.late_child w d z g large r,?_⟩
      intro _ ne y nz
      rw [old _ held,old _ a] at y
      rw [(e.saved w i a (same _ a)).2.1] at nz
      apply e.late_pivot w d z g large held r ne y
      simpa [Wedge.offset,axis,Ne.symm ne,ne] using nz
    intro k c
    obtain ⟨g,b⟩ := group k c
    rw [b]
    refine (e.part k g).safe ρ d w.valid.le base (e.relative w d z g) _ _ ?_ ?_ pivot t
    · exact fun i r => old i (e.split.closed g r)
    exact fun i r => (e.saved w _ (e.split.closed g r) (same _ (e.split.closed g r))).2.2

end

end Station
end

/-! Simultaneously construct the local name relation, its exposure proof, and the decoding entry at the new depth. -/
section
open Skew.Hubs Wedge.Replay
namespace Station
variable (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

include e d

theorem record (w : (Refill.tag x n).Known o α.zone π q s l j v B) (h : v j = 1)
    (ord : Ordered U J j M) (r : StoredAt n x.rows x.blocks o α.zone A) :
    Record x o U J q j l v A := by
  have y : domain U J = α.zone := e.area d
  have m : ∀ i, (U).ofAxis i ∈ J ↔ i ∈ α.zone := e.mem d
  refine ⟨d.width,d.rows,ord,⟨π,s,B,by rw [y];exact w⟩,?_,?_,?_,h,Subtype.val_injective,rfl,
    fun _ _ => rfl,by rw [y];exact r⟩
  · intro i t
    rw [e.owned d ((m i).mp t)]
    exact (e.live ((m i).mp t)).head
  · intro i t
    change x.root i.val = (group α root f i).val
    rw [off (mt (m i).mpr t)]
    exact d.label i
  rw [y]
  exact fun _ t => (e.live t).price

set_option maxHeartbeats 1300000 in
theorem named (w : (Refill.tag x n).Known o α.zone π q s l j v B) (h : v j = 1)
    (ord : Ordered U J j M) (r : StoredAt n x.rows x.blocks o α.zone A)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A) (pos : 0 < l) :
    ∃ Y : Tagged F (Fin n) (Fin p),
      Spin.Parallel (Spin.installed P₀ q A j v) (forget Y) ∧
      (∀ t : ℤ, 0 < t → Realizes (stretch q j t) σ (forget Y) (stars F j α.zone)) ∧
      Y ∅ 0 0 1 1 ∧ Takes (Use Q (centers f α.zone)) Y (Spin.single j v A) ∧
      book x p tip n (o+1) (stretch q j l) j (x.pile n (o+1) j).2.1 α.zone Y := by
  let c := e.record d w h ord r
  let Z := mount ord.toLocalized.block ((U).ofAxis j) j v A N
  have b : (V).B = tightMatrix q A := rfl
  have z : (V).c = Spin.atPrice q j v := rfl
  have y : domain U J = α.zone := e.area d
  have t (m : ℤ) (g : 0 < m) : Realizes (stretch q j m) σ (forget Z) (stars F j (domain U J)) :=
    ord.toLocalized.all_real b z (odd _ _) legal allow (e.stars_ok d) g
  refine ⟨Z,ord.toLocalized.same_raw b z (e.labels d (j:=j) (v:=v) (A:=A)),?_,
    ord.toLocalized.unit,?_,?_⟩
  · rw [← y]
    exact t
  · exact ord.toLocalized.trace (Q:=N) (fun k m => ⟨k.val,e.center k m,(U).own k,rfl⟩)
  rw [← y]
  exact c.log (a:=a) (tip:=tip) (Q:=N) (e.badge d) d.limit d.count (t l pos)

end Station
end

/-! Return a singleton family of representatives, using its physical badge and its equality of raw exterior responses. -/
theorem absent (x : Refill.File F) (a : Fin n → Fin p → Prop) (tip : Mem ℕ) (root : Fin n → Fin n)
    (q : Fin n → ℤ) (o : ℕ) :
    ∃ f Q, Station x a tip root o .void q (Spin.neutral F (Fin n)) f Q := by
  let Q : Fin n → Tagged F (Fin n) (Fin p) := fun _ _ _ _ _ _ => False
  refine ⟨id,Q,⟨fun _ h => h.elim,fun _ _ => rfl,fun _ h => h.elim⟩,
    fun _ h => h.elim,?_,?_,fun _ h => h.1.elim⟩
  · rintro _ _ _ _ _ ⟨_,w⟩
    exact False.elim w
  convert blankJoin (unnamed Q) using 2
  ext
  simp [centers,Spin.Structure.zone]

theorem Line.single (t : Line x a tip o q j α.zone Y) (d : saturated root α.zone)
    (raw : Spin.Parallel P₀ (forget Y))
    (same : ∀ i ∈ α.zone, ∀ k ∈ α.zone, α.together i k) :
    ∃ f Q, Station x a tip root o α q P₀ f Q := by
  let f := paste α.zone (fun _ => j) id
  have z := t.badge.shelf.held
  have y (i) (h : i ∈ α.zone) : f i = j := paste_left h
  have b (i) (h : i ∉ α.zone) : f i = i := ite_eq_right h
  have r : centers f α.zone = {j} := by
    ext i
    exact ⟨fun v => v.2.symm.trans (y _ v.1),by rintro rfl;exact ⟨z,y _ z⟩⟩
  have u : part f j = α.zone := by
    ext i
    refine ⟨fun v => ?_,y i⟩
    by_contra h
    exact h (((b i h).symm.trans (show f i = j from v)).symm ▸ z)
  have m := t.badge.shelf.real (odd _ _)
  refine ⟨f,fun _ => Y,⟨?_,b,?_⟩,d,?_,?_,?_⟩
  · intro i h
    rw [r,y _ h]
    exact Set.mem_singleton _
  · intro i h k e
    exact iff_of_true ((y _ h).trans (y _ e).symm) (same _ h _ e)
  · intro _ _ _ _ _ w
    exact (m.bound w).1.central (odd _ _) (m.bound w).2
  · rw [r]
    exact fun w x => (raw w x).trans (loneJoin m.empty j w x)
  rw [r]
  rintro _ rfl
  rw [u]
  exact t

/-! Preserve all earlier slots, install a new one, and attach every occurrence of the original input labels to its exact physical price and plate. -/
section
open Spin

set_option maxHeartbeats 1600000 in
theorem Station.push {h : v j = 1} (e : Station x a tip root o α q P₀ f Q)
    (d : Setup x p tip root) (child : Built b α π q s P₀ B)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed q s j v)
    (legal : Wedge.Legal q s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (range : b = true → ∀ i, v i ≠ 0 → q i - q j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch q j m) s (installed P₀ q A j v) (stars F j α.zone))
    (entry : (Refill.tag x n).Known o α.zone π q s l j v (B.trans (liftAt A j v h)))
    (data : StoredAt n x.rows x.blocks o α.zone A)
    (c : ∀ i ∈ α.zone, s i = tones n x.rows i) :
    ∃ f Q, Station x a tip root (o+1) (.stretchBy l α) (stretch q j l) (installed P₀ q A j v) f Q := by
  have b := Built.raise (h:=h) child pos held allow legal off sm range all
  have r := correct_side legal off c
  have y := lights held allow sm c
  have ord := e.ordered d pos held h y r off cross sm entry (with_tones c b.good.located (all _ pos))
  obtain ⟨Y,z,h₀,u,g,t⟩ := e.named d entry h ord data y r pos
  have pt := e.points entry data r
  have tr := e.tree d ord pt.exists_at pt.from_old pt.head held
    (short_node child c held (all _ pos))
  have len (i) (m : i ∈ α.zone) : (x.pile n (o+1) i).1 = l.toNat := by
    rw [filled entry m (e.live m).head]
    rfl
  apply Line.single (j:=j) (α:=.stretchBy l α) _ e.closed z (fun _ y _ z => ⟨y,z⟩)
  change Line x a tip (o+1) (stretch q j l) j α.zone Y
  refine ⟨fun _ m => raised entry m (e.live m).price,fun _ m => raised_flag entry m,
    fun _ m => extent_new entry m,e.certify entry pos held,tr,?_⟩
  refine .high (G:=Q) held (child.other held) (by omega) len ?_ (e.points entry data r)
    (e.inside h y r cross z) (fun k m => keep d.width (Nat.le_succ o) (e.part k m).badge)
    (fun _ _ => rfl) (Replay.locate z b.good.located) (fun u m => h₀ _ (by omega)) u ?_ t
  · intro i _
    rw [Int.toNat_of_nonneg pos.le]
    rfl
  rw [layer_read]
  exact g

end

/-! Combining disjoint subtrees preserves the left entries during every write of the right subtree and keeps the label semantics of both groups. -/
theorem Station.merge (u : Station x a tip root o α q P₀ f Q)
    (v : Station x a tip root m β q P₁ g R) (d : Disjoint α.zone β.zone)
    (c₀ : Setup x p tip root) (w : (Refill.tag x n).Span o m β.zone) (h : o ≤ m) :
    ∃ f G, Station x a tip root m (.merge α β) q (Spin.combine P₀ P₁) f G := by
  let Z := paste α.zone Q R
  have c : Central (unnamed Z) := by
    intro i w b x y e
    unfold unnamed Z paste at e
    split at e
    · exact u.central e
    · exact v.central e
  have split := u.split.join v.split d
  refine ⟨_,Z,split,?_,c,?_,?_⟩
  · rintro i (y|y) k e
    · exact .inl (u.closed i y k e)
    exact .inr (v.closed i y k e)
  · rw [Spin.Structure.zone,centers_paste d]
    have y : Disjoint (centers f α.zone) (centers g β.zone) :=
      d.mono (fun _ b => b.1) (fun _ b => b.1)
    have b := splice (unnamed Z) y c
    have e : Join (unnamed Z) (centers f α.zone) = Join (unnamed Q) (centers f α.zone) :=
      replaceJoin (fun k z => congrArg forget (show Z k = Q k from paste_left z.1))
    have e' : Join (unnamed Z) (centers g β.zone) = Join (unnamed R) (centers g β.zone) :=
      replaceJoin (fun k z => congrArg forget (show Z k = R k from paste_right d z.1))
    rw [e,e'] at b
    exact fun _ _ => (u.raw.combine v.raw _ _).trans (b _ _)
  rw [Spin.Structure.zone,centers_paste d]
  rintro k (b|b)
  · have stay : ∀ i k, (Spin.Structure.merge α β).together i k → k ∈ α.zone → i ∈ α.zone := by
      rintro i k (z|z) y
      · exact (Spin.Structure.member z).1
      exact (Set.disjoint_left.mp d y (Spin.Structure.member z).2).elim
    rw [u.split.part_eq split Set.subset_union_left stay (fun _ z => paste_left z) b,
      show Z k = Q k from paste_left b.1]
    apply (u.part _ b).change c₀ h (fun _ _ => rfl)
    · exact fun _ z => Refill.after w h (Set.disjoint_left.mp d (u.split.closed b z))
    exact fun _ z _ l r v => Set.disjoint_left.mp d (u.split.closed b z) (w.inside _ l r _ v)
  have stay : ∀ i k, (Spin.Structure.merge α β).together i k → k ∈ β.zone → i ∈ β.zone := by
    rintro i k (z|z) y
    · exact (Set.disjoint_left.mp d.symm y (Spin.Structure.member z).2).elim
    exact (Spin.Structure.member z).1
  rw [v.split.part_eq split Set.subset_union_right stay (fun _ z => paste_right d z) b,
    show Z k = R k from paste_right d b.1]
  exact v.part _ b

/-! Every original pair begins at a unique address numbered by its immutable input ID, even if some earlier unrelated subtrees have already written pages. -/
theorem pair_small (j i : Fin n) : ¬IndexStack.wide j {j,i} := by
  rintro ⟨k,h,r,u,d,t,y⟩
  exact y (((show k = j ∨ k = i from r).resolve_left d).trans
    ((show h = j ∨ h = i from u).resolve_left t).symm)

theorem at_zero (d : Setup x p tip root) {h : Fin p}
    (b : root i = j) (u : tip h.val = i.val) :
    book x p tip n 0 q j 0 {j,i} (ordinary F q (tones n x.rows) j {j,i} h) := by
  let M := small n x.rows
  let z := IndexStack.node M j {j,i}
  have t : ∀ k ∈ ({j,i} : Set (Fin n)), k ≠ j → k = i :=
    fun k r g => (show k = j ∨ k = i from r).resolve_left g
  have v : (↑z.1 : Set (Fin n)) = {j,i} := by ext;simp [z,IndexStack.node]
  have y : x.root (tip h.val) = j.val := by rw [u,d.label,b]
  have a : (run x p tip 0).2.2.1 j.val 0 = Slot.single (false,h.val,i.val) := by
    change (IndexStack.seed F x.width p x.root tip).2.1 j.val 0 = _
    rw [d.width,IndexStack.start_at (a:=h) d.inj y,u]
  refine ⟨∅,Sample.atom _ _,iff_of_false (notMem_empty _) (pair_small j i),fun _ _ => ?_⟩
  rw [a]
  apply Entry.binary (i:=i)
  · exact fun k m => t _ (v ▸ (show k ∈ (↑z.1 : Set (Fin n)) from m))
  change Direct _ _ (↑z.1 : Set (Fin n))
  rw [v]
  exact direct_pair _ _ _ _ t

theorem pair (d : Setup x p tip root) (ne : i ≠ j)
    (y : ∀ k ∈ ({j,i} : Set (Fin n)), π k = q k)
    (clean : (Refill.tag x n).Fresh o {j,i}) (paint : ∀ k ∈ ({j,i} : Set (Fin n)), s k = tones n x.rows k)
    (base : ∀ k ∈ ({j,i} : Set (Fin n)), π k = x.table.2 k.val)
    (v : leafTag a root tip j i) :
    ∃ f Q, Station x a tip root o (.pair j i) q (leaf F q s j {j,i}) f Q := by
  obtain ⟨g,b,h,w,t⟩ := v
  have first : j ∈ ({j,i} : Set (Fin n)) := .inl rfl
  have pair (k) : k ∈ ({j,i} : Set (Fin n)) ↔ root k = root j := by
    constructor
    · rintro (rfl|rfl)
      · rfl
      exact b.trans g.symm
    intro e
    exact or_iff_not_imp_left.mpr (fun u => d.binary k j i e (b.trans g.symm) u ne)
  have z (k) (e : k ∈ ({j,i} : Set (Fin n))) : x.pile n o k = blankPile F := by
    rw [File.pile,Refill.before clean e]
    rfl
  let Y := ordinary F q (tones n x.rows) j {j,i} h
  have l : Line x a tip o q j {j,i} Y := by
    refine ⟨?_,?_,?_,?_,.flat first (fun _ => ⟨j,i,fun _ e => e⟩)
        (fun k m => by rw [z _ m];rfl),.leaf first ⟨i,.inr rfl,ne⟩
      (fun k m => by rw [z _ m];rfl) h t rfl ?_⟩
    · intro k e
      constructor
      · rw [Refill.before clean e,File.seed,d.label k,(pair _).mp e,g]
      rw [File.price,Refill.before clean e]
      exact (base _ e).symm.trans (y _ e)
    · intro k e
      refine iff_of_false (not_yet clean e) ?_
      rintro ⟨rfl,u⟩
      exact pair_small _ _ u
    · intro k e
      rw [extent_away (Nat.zero_le o) (fun m _ l => clean m l _ e),Set.ncard_pair ne.symm]
      rfl
    · intro ρ w _ base₀ _ p₀ h₀ _ same pivot t
      apply Look.Marked.empty
      rw [← (same _ first).len,z _ first]
      rfl
    rw [z _ first]
    exact remain d.width (Nat.zero_le o) (i:=j) (h:=0) (Nat.zero_le _) (at_zero d b w)
  apply Line.single (α:=.pair j i) l _ _ (fun _ y _ z => ⟨y,z⟩)
  · exact fun k m u e => (pair _).mpr (e.trans ((pair _).mp m))
  unfold Y
  rw [forget_ordinary,flip_signs first paint]
  exact fun _ _ => Iff.rfl

/-! End-to-end correctness of the indexed postorder scan on a routed forest with the pivot preference invariant. -/
section
open Spin

set_option maxHeartbeats 1300000 in
theorem place (c₀ : Setup x p tip root) (w : Orders x b o α π q s P₀ B)
    (t : α.Pairs (leafTag a root tip))
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (Refill.tag x n).Fresh o α.zone) :
    ∃ f Q, Station x a tip root (o+α.nodes) α q P₀ f Q := by
  induction w with
  | void => exact absent _ _ _ _ _ _
  | pair d v _ => exact pair c₀ d v clean paint base t
  | merge c d w h k =>
    obtain ⟨f,G,v⟩ := h t.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left)
    obtain ⟨b,H,z⟩ := k t.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span)
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.merge z w c₀ d.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross sm range all entry data ih =>
    obtain ⟨f,G,v⟩ := ih t base paint clean
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.push c₀ c.kept.taped.built pos held allow legal off cross sm range all entry data paint
  | adjust _ _ y v =>
    obtain ⟨f,G,k⟩ := v t (fun _ q => (y _ q).1.trans (base _ q))
      (fun _ q => (y _ q).2.2.trans (paint _ q)) clean
    exact ⟨_,_,k.change c₀ (fun _ m => (y _ m).2.1)⟩

theorem complete (c₀ : Setup x p tip root)
    (w : Orders x b 0 α π q (tones n x.rows) P₀ B)
    (t : α.Pairs (leafTag a root tip))
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val) (num : x.count = α.nodes) :
    ∃ f Q, Station x a tip root x.count α q P₀ f Q := by
  rw [num,← Nat.zero_add α.nodes]
  exact place c₀ w t base (fun _ _ => rfl) (by intro _ h;omega)

end

end NR53.Branched.Restitch
