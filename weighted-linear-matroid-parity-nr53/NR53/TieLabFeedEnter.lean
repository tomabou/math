import NR53.TieLabGlueLocate
import NR53.PressAfter

/-! Recover complete owner labels on all real axes using the stored chart and pair addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open scoped Classical
open Wedge.Spin.ByOwner
open Nested.Seats
open Repair.Actual Repair.Actual.Forest
variable {lit : Mem Bool} {key : ℕ} {d₀ : Packing.IndexStack F}

theorem legs (u : Aligned a α) (b : Spin.Built m₀ α π q s P₀ A₀)
    (o : Represents z v a α) (i j : Fin p) (w y : Bool) :
    α.together (a.leg (i,w)) (a.leg (j,y)) ↔ label z v i.val = label z v j.val := by
  have side (k : Fin n) (j : Fin p) (w : Bool) :
      α.together k (a.leg (j,w)) ↔ α.together k (a.leg (j,false)) := by
    cases w
    · rfl
    exact (same_end u b j k).symm
  rw [side _ j y,o]
  exact ⟨fun h => Spin.Structure.symm ((side _ _ w).mp (Spin.Structure.symm h)),
    fun h => Spin.Structure.symm ((side _ _ w).mpr (Spin.Structure.symm h))⟩

theorem tags (h : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (named : Names (layout τ) v)
    (b : Archived (layout τ) α q x m₀ t)
    (o : Represents z v (layout τ) α) : Tags α z.1.1.1.2.1 := by
  obtain ⟨_,_,_,k,_⟩ := b.stored
  have pair (i j : Fin p) (d e : Bool) :
      α.together ((layout τ).leg (i,d)) ((layout τ).leg (j,e)) ↔
        z.1.1.1.2.1 ((layout τ).leg (i,d)).val = z.1.1.1.2.1 ((layout τ).leg (j,e)).val := by
    rw [leg_label h c named,leg_label h c named]
    exact legs b.sites k.taped.built o i j d e
  intro i hi j
  rw [b.sites.zone] at hi
  obtain ⟨⟨r,d⟩,rfl⟩ := hi
  constructor
  · intro a
    have v := (Spin.Structure.member a).2
    rw [b.sites.zone] at v
    obtain ⟨⟨p,e⟩,rfl⟩ := v
    exact (pair r p d e).mp a
  intro a
  have v := in_domain h c named r j (a.symm.trans (leg_label h c named r d))
  obtain ⟨⟨p,e⟩,rfl⟩ := v
  exact (pair r p d e).mpr a

/-! Relate numerical membership and color counts to the row-prefix census. -/
def Prefix (n d : ℕ) (lit : Mem Bool) :=
  ∀ i : Fin n, lit i.val = true ↔ i.val < d

theorem Prefix.first (h : Prefix n d lit) : Glue.RowFirst n lit := by
  intro i hi j hj v u
  exact ((h ⟨i,hi⟩).mp v).trans_le (le_of_not_gt (fun k => u ((h ⟨j,hj⟩).mpr k)))

theorem Prefix.count [NeZero n] (h : Prefix n d lit) (w : d ≤ n)
    (heads : Mem ℕ) (key : ℕ) :
    (heightSet n (members n heads key) lit).card = (counts heads d).1 key := by
  rw [hist]
  apply card_bij (fun i _ => i.val)
  · intro i b
    obtain ⟨_,u,y⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_range.mpr ((h i).mp y),(member_at i).mp u⟩
  · exact fun _ _ _ _ v => Fin.ext v
  intro j b
  obtain ⟨u,y⟩ := mem_filter.mp b
  let i : Fin n := ⟨j,(mem_range.mp u).trans_le w⟩
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(member_at i).mpr y,(h i).mpr (mem_range.mp u)⟩,rfl⟩

theorem source_prefix (h : Filed τ C s z) (c : InSync (layout τ) C s x) :
    Prefix n z.1.1.1.1.2 x.1.2.1 := by
  intro i
  have q := congrFun (c.axes.trans h.trace.paint.symm) i
  change (if x.1.2.1 i.val then (1:ℤ) else -1) =
    (if Skew.Hubs.side (Front.small n z.1.1.1.1.2) i then 1 else -1) at q
  simp only [Restart.side_eq,rowBits,decide_eq_true_eq] at q
  split_ifs at q <;> grind

/-! Assemble the numerical observation request from a no-exchange sheet and the two bit masks. -/
section
open Restart Refill Postorder Postorder.Split
variable {old next : Mem Bool} {cap : ℕ} {Y₀ : Sheet F}

def job (y : Sheet F) := compileJob (normInput y)

def supply (y : Sheet F) (old next : Mem Bool) (cap : ℕ) : Raise.Batch F :=
  let x := press y
  ((((job y).width,y.1.1.1.1.1.2),y.2.1.1.1,cap),
    ((y.2.1.2.1,old,next,x.1.2),y.1.1.1.1.2.1),
    x.1.1,x.2,spansOf y.2.2.1.2.1 (job y))

theorem idle (a : Layout p S n) (J : Selection p) : a.order (J ∆ J) = [] := by
  rw [symmDiff_self]
  unfold Layout.order
  generalize (univ : Finset (Fin p)).toList = xs
  induction xs with
  | nil => rfl
  | cons i xs h => change Spin.legs a.leg ∅ xs = [] at h; simp [Spin.legs,h]

theorem same_color (b : Holds A w L J S a d v l x)
    (e : Tight A w L J S J S) (i : Fin n) :
    (replace (revision n r p v l l x)).1.2.1 i.val = x.1.2.1 i.val := by
  apply stable b b.mask e
  rw [Layout.used,idle,List.nil_append,a.single]
  rintro ⟨j,h,_⟩
  exact h j.property

/-! Show that an idle basis exchange gives the compressed tape a zero-length exchange list. -/
theorem bound_economy (q : Economy n lit t) : Economy n lit (boundPacket n t) :=
  ⟨q.compact,q.distinct⟩

def Allowed (y : Sheet F) :=
  Economy (job y).width y.2.2.1.2.1 (job y).1 ∧
    Pages.ValidInput y.2.2.1.2.1 (job y) []

set_option maxHeartbeats 1400000 in
theorem allowed (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks l J S) (e : Tight A w L J S J S) :
    Allowed (sheet r p z v l l x) := by
  obtain ⟨τ,h,q⟩ := normalized_license a₀ c e
  have u := (original_color a₀ b₀).1
  have d := economy_of_trace u h.2.2.2.1
  rw [idle] at q
  exact ⟨bound_economy d,q,(bound_economy d).compact,(Reduce.Peel.initial_pad z).clean x⟩

/-! Only the n stored color bits are relevant to all compressed-density certificates. -/
theorem transfer {f : Refill.File F} {vs : Fast.Ranges}
    (u : Directory n old f vs) (g : ∀ i : Fin n, next i.val = old i.val) :
    Directory n next f vs := by
  have e : Bands.rowSet n next = Bands.rowSet n old := by
    ext i
    simp only [Bands.rowSet,mem_filter,g]
  refine ⟨u.actual,u.indexed,u.small,by rw [e];exact u.short,?_,?_⟩
  · intro o h
    obtain ⟨i,k,t⟩ := u.row o h
    exact ⟨i,k,(g i).trans t⟩
  intro m e α c π p σ P A w b t k
  obtain ⟨v,j⟩ := u.piece w b t k
  refine ⟨v,?_⟩
  simp only [g]
  exact j

theorem Allowed.directory [NeZero (job Y₀).width]
    {r p : ℕ} {S : Selection r} {a : Layout p S (job Y₀).width}
    {α : Spin.Structure (Fin (job Y₀).width)} {q : Fin (job Y₀).width → ℤ}
    (h : Allowed Y₀) (b : Archived a α q (press Y₀).1 true (press Y₀).2)
    (e : ∀ i : Fin (job Y₀).width, (press Y₀).1.1.2.1 i.val = Y₀.2.2.1.2.1 i.val)
    (old next : Mem Bool) (cap : ℕ) :
    let B := supply Y₀ old next cap
    Directory (job Y₀).width B.raw.2.1 B.run.file B.runs := by
  obtain ⟨_,_,_,k,_⟩ := b.stored
  exact transfer (h.1.directory h.2 k b.length _ _ _) e

/-! The old chart supplies every address needed by a restart after repricing. -/
section
open Substitute.Pool
variable {c : Fin p → ℤ} {B₀ : Raise.Batch F}

structure Position (Y : Sheet F) (B : Raise.Batch F) (a : Layout p S n) : Prop where
  lit : ∀ j, B.raw.2.1 (a.unit j).val = true
  seat : ∃ f₀, Locates (sent Y).1 a f₀ ∧
    ∃ b, ∀ j : ↥S, B.raw.2.1 (f₀ (.inr j,true)).val = b

structure Entered (Y : Sheet F) (B : Raise.Batch F) (a : Layout p S n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h)
    (J V : Selection p) (l : Answer) : Prop where
  point : Position Y B a
  first : Glue.RowFirst n B.raw.2.1
  marked : ∃ α q, Raise.Valid B a α q A c L J V l ∧
    Restitch.Played (orderTag n B.tape) α.zone (leafFees n B.start)

theorem position (h : Filed τ C s z) (u : Names (layout τ) v)
    (b : Masks l J S) (k : Colors τ x)
    (e : ∀ i : Fin n, B₀.raw.2.1 i.val = x.1.2.1 i.val) :
    Position (sheet r p z v l l x) B₀ (layout τ) := by
  obtain ⟨w,g,m⟩ := k
  refine ⟨fun j => (e _).trans (w j),
    injectName τ (Subset.refl _),?_,g,fun j => (e _).trans (m j)⟩
  exact locates (y:=transition (normInput (sheet r p z v l l x))) h u b (Subset.refl _)

theorem limit [NeZero n] (h : Source A w J S τ C s z)
    (u : Chart A w J S L z R P f m g) (b : Holds A w L J S (layout τ) z.1.1.1.1.2 v l x)
    (e : Prefix n z.1.1.1.1.2 lit)
    (r : ∀ i ∈ V, (counts z.1.1.1.2.1 z.1.1.1.1.2).1 (label z v i.val) ≤ cap) :
    ∀ i ∈ V, ∀ j : Bool, (heightSet n (members n z.1.1.1.2.1
      (z.1.1.1.2.1 ((layout τ).leg (i,j)).val)) lit).card ≤ cap := by
  intro i a j
  rw [e.count (in_rows b),leg_label h u b.names]
  exact r i a

/-! Certify the complete batch on the ordinary no-exchange path, preserving the root identifiers. -/
set_option maxHeartbeats 3000000 in
theorem enter [NeZero z.1.1.1.1.1]
    (a₀ : Branched.Full A (markedCost c (chosen p old)) L J S l (z,x,v) d₀)
    (b₀ : anchored z) (m₀ : Masks l J S) (d : Completed A J S)
    (a : chosen p next = align J (chosen p old) V)
    (y : ∀ i ∈ V, (counts z.1.1.1.2.1 z.1.1.1.1.2).1 (label z v i.val) ≤ cap) :
    let Y := sheet r p z v l l x
    ∃ book : Layout p S z.1.1.1.1.1, Entered Y (supply Y old next cap) book A c L J V l := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have e₀ := h.filed.length
  have e₁ := k.length
  subst n
  subst N
  let n := z.1.1.1.1.1
  let Y := sheet r p z v l l x
  let B := supply Y old next cap
  let : NeZero (job (sheet r p z v l l x)).width := (inferInstance : NeZero z.1.1.1.1.1)
  have q : Quotes.Exact n (start z 0) x.2 := a₀.split
  obtain ⟨α,u,o⟩ := Renew.archive h k g.names m q
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  obtain ⟨b,β,w,o₀⟩ := Renew.peeled u g o tw
  have e : Tight A (markedCost c (chosen p old)) L J S J S := Tight.refl d
  obtain ⟨q',r',_⟩ := w.change b m₀ e
  have same (i : Fin n) : B.raw.2.1 i.val = x.1.2.1 i.val := same_color b e i
  have pre : Prefix n z.1.1.1.1.2 B.raw.2.1 :=
    fun i => by rw [same];exact source_prefix h.filed m i
  have u₀ : Archived (layout τ) β q' (press Y).1 true (press Y).2 := r'.1
  refine ⟨layout τ,position h.filed g.names m₀ (colors k h.filed a₀.sparse m) same,
    pre.first,β,q',?_,w.played b m₀ e⟩
  exact ⟨rfl,rfl,b.next m₀ e,b.twins tw m₀ e,u₀,
    (allowed a₀ b₀ m₀ e).directory u₀ same old next cap,
    tags h k g.names w o₀,a,limit h k g pre y⟩

end

end

end NR53.Branched.Rescan.Renew.Feed
