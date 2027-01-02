import NR53.TieLabTagRoots
import NR53.RestartSorted
import NR53.RankTwo

/-! The start test accepts one and only one block per positive top component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]

namespace Segment
variable (v : Segment vr γ b j l) (t : Tagged n α heads y vr) (u : Root α 0 γ b)

include v t u

theorem first_test (r : j ≤ k) (s : k < j+l) :
    begins heads y vr k = true ↔ k = j := by
  have h := s.trans_le v.room
  have q := (v.belongs_iff t u h).mpr ⟨r,s⟩
  have w := (Nat.sub_le k 1).trans_lt h
  simp only [begins,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    q,v.belongs_iff t u w]
  omega

theorem begun : begins heads y vr j = true :=
  (v.first_test t u le_rfl (Nat.lt_add_of_pos_right v.pos)).mpr rfl

theorem skipped (r : j < k) (s : k < j+l) :
    begins heads y vr k ≠ true :=
  mt (v.first_test t u r.le s).mp r.ne'

theorem blocks : blockCount heads y vr j = l := by
  let f (k) := decide (blockKey heads y vr k = blockKey heads y vr j)
  let a := enumerate f vr.1.1
  have g := enumerate_spec f vr.1.1
  have e : (range a.1).image a.2 = Finset.Ico j (j+l) := by
    ext k
    rw [mem_Ico]
    constructor
    · intro w
      obtain ⟨i,z,rfl⟩ := mem_image.mp w
      obtain ⟨b,h⟩ := g.valid _ (mem_range.mp z)
      exact (v.belongs_iff t u b).mp (of_decide_eq_true h)
    rintro ⟨b,h⟩
    have r := h.trans_le v.room
    have z : f k = true := decide_eq_true ((v.belongs_iff t u r).mpr ⟨b,h⟩)
    obtain ⟨i,l,c⟩ := g.all _ r z
    exact mem_image.mpr ⟨_,mem_range.mpr l,c⟩
  have d : Set.InjOn a.2 (range a.1) :=
    fun _ h _ b => g.inject _ (mem_range.mp h) _ (mem_range.mp b)
  have w := congrArg Finset.card e
  rw [card_image_iff.mpr d,card_range,Nat.card_Ico,Nat.add_sub_cancel_left] at w
  exact w

end Segment

/-! Conversely, each accepted block is the beginning of one certified top component. -/
theorem Tagged.beginning (h : Tagged n α heads y vr) (r : k < vr.1.1)
    (w : begins heads y vr k = true) :
    ∃ γ b, Root α 0 γ b ∧ Segment vr γ b k (blockCount heads y vr k) := by
  obtain ⟨γ,b,u,l,t⟩ := h.row (h.full.partition.room r)
  obtain ⟨j,m,g⟩ := h.segment u (by omega)
  obtain ⟨a,d⟩ := (g.pages h.full r).mp ⟨l,t⟩
  rw [(g.first_test h u a d).mp w]
  exact ⟨_,_,u,(g.blocks h u).symm ▸ g⟩

theorem Tagged.unique (h : Tagged n α heads y vr)
    (r : k < vr.1.1) (w : begins heads y vr k = true)
    (d : j < vr.1.1) (s : begins heads y vr j = true)
    (m : blockKey heads y vr j = blockKey heads y vr k) : j = k := by
  obtain ⟨_,_,u,g⟩ := h.beginning r w
  obtain ⟨a,e⟩ := (g.belongs_iff h u d).mp m
  exact (g.first_test h u a e).mp s

/-! Group one owner at a time and put the selected rows first. Reverse addresses outside the owner are set to the local width. -/
section
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}

def members (n : ℕ) (heads : Mem ℕ) (k : ℕ) : Mem Bool :=
  tab false n (fun i => decide (heads i = k))

def guardPos (n : ℕ) (w : Mem Bool) (v : Addresses) : Addresses :=
  (v.1,v.2.1,tab v.1.1 n fun i => if w i then v.2.2 i else v.1.1)

def roster (n : ℕ) (w lit : Mem Bool) :=
  guardPos n w (Restart.sort w lit n)

structure Ranked (v : Addresses) (w lit : Mem Bool) (e : Fin m ↪ Fin n) : Prop where
  size : v.1.1 = m
  bound : v.1.2 ≤ m
  index : Relay.Index e v.2.1 v.2.2
  row : ∀ i : Fin m, i.val < v.1.2 ↔ lit (e i).val = true
  domain : ∀ i : Fin n, i ∈ Set.range e ↔ w i.val = true

theorem member_at (x : Fin n) : members n heads k x.val = true ↔ heads x.val = k := by
  rw [members,tab_in _ _ x.isLt,decide_eq_true_eq]

theorem ranked (n : ℕ) (w lit : Mem Bool) :
    ∃ e : Fin (roster n w lit).1.1 ↪ Fin n, Ranked (roster n w lit) w lit e := by
  change ∃ e : Fin (Restart.sort w lit n).1.1 ↪ Fin n, Ranked (roster n w lit) w lit e
  obtain ⟨e,h,t⟩ := Restart.sorted w lit n
  refine ⟨e,h.size,h.bound,⟨h.label,?_,?_⟩,h.row,t⟩
  · intro j
    dsimp only [roster,guardPos]
    rw [tab_in _ _ (e j).isLt,ite_eq_left ((t _).mp ⟨j,rfl⟩)]
    exact h.pos j
  intro i d
  dsimp only [roster,guardPos]
  rw [tab_in _ _ i.isLt,ite_eq_right (mt (t i).mpr d)]

/-! Count the width and row count by two finite bijections. No cardinality is used as an instruction. -/
section

def widthSet (n : ℕ) (w : Mem Bool) := Finset.univ.filter fun i : Fin n => w i.val = true
def heightSet (n : ℕ) (w lit : Mem Bool) :=
  Finset.univ.filter fun i : Fin n => w i.val = true ∧ lit i.val = true

variable (q : Ranked v w lit e)
include q

theorem Ranked.width : (widthSet n w).card = m := by
  calc
    _ = (Finset.univ : Finset (Fin m)).card := by
      symm
      apply card_bij (fun i _ => e i)
      · exact fun i _ => mem_filter.mpr ⟨mem_univ _,(q.domain _).mp ⟨i,rfl⟩⟩
      · exact fun i _ j _ h => e.injective h
      intro i h
      obtain ⟨j,rfl⟩ := (q.domain i).mpr (mem_filter.mp h).2
      exact ⟨j,mem_univ _,rfl⟩
    _ = m := by simp

theorem Ranked.rows : (heightSet n w lit).card = v.1.2 := by
  let f (i : Fin v.1.2) := (⟨i.val,i.isLt.trans_le q.bound⟩ : Fin m)
  calc
    _ = (Finset.univ : Finset (Fin v.1.2)).card := by
      symm
      apply card_bij (fun i _ => e (f i))
      · intro i _
        exact mem_filter.mpr ⟨mem_univ _,(q.domain _).mp ⟨_,rfl⟩,(q.row _).mp i.isLt⟩
      · exact fun i _ j _ h => Fin.ext (congrArg (fun x : Fin m => x.val) (e.injective h))
      intro i h
      obtain ⟨_,a,b⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := (q.domain i).mpr a
      exact ⟨⟨_,(q.row j).mpr b⟩,mem_univ _,rfl⟩
    _ = v.1.2 := by simp

theorem Ranked.prefix :
    (Finset.univ.filter fun i : Fin m => lit (e i).val = true).card = v.1.2 := by
  rw [← q.rows]
  apply card_bij (fun i _ => e i)
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,(q.domain _).mp ⟨_,rfl⟩,(mem_filter.mp h).2⟩
  · exact fun i _ j _ h => e.injective h
  intro i h
  obtain ⟨_,a,b⟩ := mem_filter.mp h
  obtain ⟨j,rfl⟩ := (q.domain i).mpr a
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

end

/-! The body of a nonempty top component is exactly one sorted group. -/
theorem Root.total (t : Root α c γ b) (x : Fin n) (h : x ∈ γ.zone)
    (z : Fin n) (u : z ∈ γ.zone) : γ.together x z := by
  induction t with
  | pair | stem => exact ⟨h,u⟩
  | left _ ih | right _ ih => exact ih h u

theorem Segment.entire (t : Segment vr γ b j l)
    (h : Tagged n α heads y vr) (u : Root α 0 γ b)
    (q : Ranked v (members n heads (blockKey heads y vr j)) lit e) :
    Entire e γ := by
  refine ⟨?_,u.total⟩
  ext i
  rw [q.domain,member_at,t.class_of h u]
  exact eq_comm

theorem Segment.loaded (t : Segment vr γ b j l) (d : Directory n lit y vr)
    (u : Root α 0 γ b) (a : Entire e γ)
    (h : Kept (orderTag n y.tape).Known true 0 α π P σ Y A)
    (size : y.count = α.nodes) :
    0 < (Finset.univ.filter fun i : Fin m => lit (e i).val = true).card := by
  obtain ⟨_,_,z⟩ := u.tape h
  have b₀ : b < b+γ.nodes := Nat.lt_add_of_pos_right (t.nodes d.indexed)
  have v : b+γ.nodes ≤ y.count := by rw [size];simpa using u.limits.2
  obtain ⟨i,g,l⟩ := d.row b (b₀.trans_le v)
  have x : i ∈ γ.zone := restricted z le_rfl b₀ g
  rw [a.size] at x
  obtain ⟨i,rfl⟩ := x
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩

/-! Extract the principal alternating matrix from a rectangular raw board. -/
def display (g : Flip.Board F) (v : Addresses) : Sparse.Display F :=
  (v.1,rectangle v.1.2 v.1.1 (fun i j => Flip.cell g (v.2.1 i) (v.2.1 j)),fun _ => 0)

theorem Ranked.color (q : Ranked v w g.2.1 e) (u : Flip.Encodes g J side) (i : Fin m) :
    rowBits m v.1.2 i = side (e i) := by
  apply Bool.eq_iff_iff.mpr
  rw [rowBits,decide_eq_true_eq,q.row,u.color]

theorem Ranked.display (q : Ranked v w g.2.1 e) (u : Flip.Encodes g J side) :
    Sparse.Displays v.1.2 (J.submatrix e e) 0 (Forest.display g v) := by
  refine ⟨Prod.ext q.size rfl,u.alt.pull e,?_,?_,fun _ => rfl⟩
  · intro i j t
    rw [q.color u,q.color u,u.graded _ _ t]
    cases side (e i) <;> decide
  intro i j a
  dsimp only [Forest.display]
  rw [rectangle_in _ a (j.isLt.trans_eq q.size.symm),q.index.forward,q.index.forward,u.read]
  rfl

theorem Ranked.tones (q : Ranked v w g.2.1 e) (u : Flip.Encodes g J side) :
    signs side ∘ e = Branched.tones m v.1.2 := by
  funext i
  simp only [Function.comp_apply,Branched.tones,Branched.signs,q.color u]

/-! A top piece contains either both physical legs or neither, even when the piece has no positive branch. -/
section
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}

theorem Root.both (u : Root α 0 γ b) (h : Aligned book α)
    (t : Spin.Built r₀ α π P σ Y A) (i : Fin p) :
    book.leg (i,false) ∈ γ.zone ↔ book.leg (i,true) ∈ γ.zone := by
  have d := separate_tops t
  have e := Rescan.Renew.same_end h t i
  exact ⟨fun v => u.reaches d v ((e _).mp (u.one _ v _ v)),
    fun v => u.reaches d v ((e _).mpr (u.one _ v _ v))⟩

def ownerPairs (book : Layout p S n) (γ : Spin.Structure (Fin n)) :=
  Finset.univ.filter (fun i => book.leg (i,false) ∈ γ.zone)

theorem Root.pair_set (u : Root α 0 γ b) (h : Aligned book α)
    (t : Spin.Built r₀ α π P σ Y A) (i : Fin p) (d : Bool) :
    i ∈ ownerPairs book γ ↔ book.leg (i,d) ∈ γ.zone := by
  simp only [ownerPairs,mem_filter,mem_univ,true_and]
  cases d with
  | false => rfl
  | true => exact u.both h t i

theorem Root.place (u : Root α 0 γ b) (h : Aligned book α)
    (t : Spin.Built r₀ α π P σ Y A) (d : Entire e γ) :
    ∃ f : (↥(ownerPairs book γ) × Bool) ≃ Fin m,
      ∀ i, e (f i) = book.leg (i.1.val,i.2) := by
  let V := ownerPairs book γ
  have inRange (i : ↥V × Bool) : ∃ j, e j = book.leg (i.1.val,i.2) :=
    d.size.subset ((u.pair_set h t _ _).mp i.1.property)
  choose f hf using inRange
  have inj : Function.Injective f := by
    intro i j z
    have r := book.pair ((hf i).symm.trans ((congrArg e z).trans (hf j)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst r)) (congrArg (fun x : Fin p × Bool => x.2) r)
  have sur : Function.Surjective f := by
    intro i
    have x : e i ∈ γ.zone := active e d.size i
    have z := u.sub x
    rw [h.zone] at z
    obtain ⟨⟨k,c⟩,q⟩ := z
    have v : k ∈ V := (u.pair_set h t k c).mpr (q.symm ▸ x)
    exact ⟨(⟨k,v⟩,c),e.injective ((hf _).trans q)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

/-! Restrict the raised pair charges to a complete top component. The auxiliary set predicate records closure under these pairs. -/
theorem Root.task (u : Root α 0 γ b) (h : Aligned book α)
    (t : Spin.Built r₀ α π P σ Y A) (d : Entire e γ) (z : Rates book U w' L init) :
    ∃ (V : Selection p) (τ : Reprice.Task (↥V) m), Placed book τ e ∧ Tolls τ (init ∘ e) := by
  obtain ⟨f,q⟩ := u.place h t d
  let V := ownerPairs book γ
  let τ : Reprice.Task (↥V) m :=
    { place := f
      toll := fun i => pairFee U w' i.val
      even := fun i => by unfold pairFee;split <;> omega
      viable := fun Z => γ.Closed (book.order (Z.image Subtype.val)) }
  refine ⟨V,τ,fun i b => q (i,b),?_⟩
  intro i
  change init (e (f (i,false)))+init (e (f (i,true))) = pairFee U w' i.val
  rw [q,q]
  exact z.pair _

theorem Placed.twins (u : Placed book τ e) (z : Twin book σ) :
    Twins (Recording.label τ) (σ ∘ e) := by
  intro i j h
  have r := (Gauge.names τ i j).mp h
  obtain ⟨a,v⟩ := u.named i
  obtain ⟨b,w⟩ := u.named j
  simp only [Function.comp_apply,v,w,r]
  exact Twin_at z _ _ _

/-! Recover the partner and a common second-leg name by translating scalar global addresses. -/
structure LegNames (book : Layout p S n) (labels mates : Mem ℕ) : Prop where
  label : ∀ i d, labels (book.leg (i,d)).val = (book.leg (i,true)).val
  mate : ∀ i d, mates (book.leg (i,d)).val = (book.leg (i,!d)).val

def remap (v : Addresses) (f : Mem ℕ) : Mem ℕ :=
  tab 0 v.1.1 (fun i => v.2.2 (f (v.2.1 i)))

theorem LegNames.label_at (t : LegNames book labels mates)
    (g : Placed book τ e) (i : Fin m) :
    labels (e i).val = (e (Recording.label τ i)).val := by
  obtain ⟨d,x⟩ := g.named i
  rw [x,t.label,Recording.label,Reprice.Task.snd,g]

theorem LegNames.mate_at (t : LegNames book labels mates)
    (g : Placed book τ e) (i : Fin m) :
    mates (e i).val = (e (Gauge.peer τ i)).val := by
  rcases τ.pairs i rfl with r|r
  · rw [r,Gauge.peer_first,Reprice.Task.fst,Reprice.Task.snd,g,g,t.mate]
    rfl
  rw [r,Gauge.peer_second,Reprice.Task.snd,Reprice.Task.fst,g,g,t.mate]
  rfl

/-! The local numerical labels and fees are the exact padded arrays in the executable input contract. -/
def localFees (v : Addresses) (f : Mem ℤ) := tab 0 v.1.1 (fun i => f (v.2.1 i))

theorem Ranked.fee (h : Ranked v w lit e) (fees : Mem ℤ) (i : Fin m) :
    localFees v fees i.val = fees (e i).val := by
  rw [localFees,tab_in _ _ (i.isLt.trans_eq h.size.symm),h.index.forward]

theorem Ranked.padded (h : Ranked v w lit e) (fees : Mem ℤ) :
    localFees v fees = padAxes ((fun i : Fin n => fees i.val) ∘ e) 0 := by
  rw [localFees,h.size,pad_tab]
  congr 1
  funext i
  rw [h.index.forward]
  rfl

theorem Ranked.label (h : Ranked v w lit e) (t : LegNames book labels mates)
    (g : Placed book τ e) :
    remap v labels = Sparse.canonical τ := by
  rw [remap,h.size,pad_tab,Sparse.canonical]
  congr 1
  funext i
  rw [h.index.forward,t.label_at g,h.index.reverse]

theorem Ranked.partner (h : Ranked v w lit e) (t : LegNames book labels mates)
    (g : Placed book τ e) :
    Sparse.Adjacent τ (remap v mates) := by
  intro i
  rw [remap,tab_in _ _ (i.isLt.trans_eq h.size.symm),h.index.forward,
    t.mate_at g,h.index.reverse]

end

end

end NR53.Repair.Actual.Forest
