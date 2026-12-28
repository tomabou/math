import GMP.Panels.Schedule.DirectStep
import GMP.Panels.Schedule.Signal

/-!
# Original labels behind the realized rows of one descent

At most one claimed row per group survives a scan of the new terminal
table. Read that row against each of the two ledgers. Equal counts have
unchanged contributions. Rule S charges no old labels, while rule T
charges at most the sizes of the two sheets.
-/

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


/-- The representative row of a touched group is the first direct
record or the row named by the terminal in the updated ledger. -/
def Claim (h : FrozenChart G s t k a) (L : Ledger) (r : Row n m) : h.Group → Prop
  | .inl J => (h.word r).kind = 3 ∧ (h.word r).shell = h.topID J ∧
      (terminal L (h.topID J)).2.1 = r.val
  | .inr p => (h.word r).kind = 1 ∧ second r = false ∧ r.val / 4 = p.val.val

theorem direct_iff (live : h.allocatedRow r) :
    (h.word r).kind = 1 ∧ second r = false ↔
      ∃ p : h.Loose, h.tag r = p.val.val ∧ r.val / 4 = p.val.val := by
  cases read : h.unpack r with
  | none => exact (h.unpack_empty.mp read live).elim
  | some v =>
    rw [h.word_of read,h.record_kind]
    constructor
    · rintro ⟨kind,side⟩
      rcases v with z|⟨J|p,j,q,l,sound⟩
      · cases kind
      · cases q <;> cases kind
      have tp := h.tag_pos (p := p) read side rfl
      refine ⟨p,(h.tag_iff live p.val).mpr ⟨_,read,side,p,rfl,rfl⟩,by omega⟩
    rintro ⟨p,eq,_⟩
    obtain ⟨d,u,side,q,g,_⟩ := (h.tag_iff live p.val).mp eq
    obtain rfl : v = .inr d := Option.some.inj (read.symm.trans u)
    exact ⟨by simp [species,g],side⟩

theorem Claim.direct (live : h.allocatedRow r) :
    Claim h L r (.inr p) ↔ h.tag r = p.val.val := by
  constructor
  · rintro ⟨kind,side,id⟩
    obtain ⟨q,tag,key⟩ := (direct_iff live).mp ⟨kind,side⟩
    exact tag.trans (key.symm.trans id)
  intro tag
  obtain ⟨d,read,side,q,g,e⟩ := (h.tag_iff live p.val).mp tag
  have tp := h.tag_pos read side g
  refine ⟨?_,side,by rw [←e];omega⟩
  rw [h.word_of read,h.record_kind]
  simp [species,g]

theorem Claim.functional {g' : h.Group} (left : Claim h L r g) (right : Claim h L r g') :
    g = g' := by
  rcases g with J|p <;> rcases g' with K|q
  · exact congrArg Sum.inl (h.id_inj (left.2.1.symm.trans right.2.1))
  · exact absurd (left.1.symm.trans right.1) (by decide)
  · exact absurd (left.1.symm.trans right.1) (by decide)
  exact congrArg Sum.inr (Subtype.ext (Fin.ext (left.2.2.symm.trans right.2.2)))

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


variable (Y : (B.view ε).Day Z)

theorem Claim.one (mr : r ∈ sequenceOf Z (k+1)) (mw : w ∈ sequenceOf Z (k+1))
    (x : Claim h L r g) (y : Claim h L w g) (ok : (B.view ε).Day Z) :
    r = w := by
  rcases g with J|p
  · exact Fin.ext (x.2.2.symm.trans y.2.2)
  exact ok.unique_tag (u := p.val) mr mw
    ((Claim.direct ((B.view ε).issued r (ok.available mr))).mp x)
    ((Claim.direct ((B.view ε).issued w (ok.available mw))).mp y)

theorem rose (g : h.Group) :
    (∃ i, (Y.sheet.slot i).group = g) ↔ B.count g < (B.next Y).count g := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (B.slot_lower Y.relabel.1 i).trans_le (B.slot_upper Y.relabel.1 i)
  intro gain
  obtain ⟨i,b,_⟩ := (B.interval Y.relabel.1).mpr ⟨gain,le_rfl⟩
  exact ⟨i,b⟩

theorem touched (paired : Corridor.Paired (k+1) Z) (fresh : (B.next Y).LedgerOK ε L)
    (g : h.Group) :
    (∃ r ∈ sequenceOf Z (k+1), Claim h L r g) ↔ B.count g < (B.next Y).count g := by
  rcases g with J|p
  · constructor
    · rintro ⟨r,mem,kind,shell,_⟩
      obtain ⟨K,⟨d,read,group⟩,id⟩ := h.shell_owner kind.ge
      obtain rfl : J = K := h.id_inj (shell.symm.trans id)
      obtain ⟨i,eq⟩ := Y.entry_item paired mem read
      exact (rose Y _).mp ⟨i,by rw [eq,group]⟩
    intro gain
    have used := (Nat.zero_le _).trans_lt gain
    obtain ⟨i,g,key,_⟩ := B.new_head Y.relabel.1 gain
    let r := h.position (.inr (Y.sheet.slot i)) false
    have read : h.unpack r = some (.inr (Y.sheet.slot i)) := h.first_read _
    have e : r.val = 2*num ((B.next Y).anchor J used) := by
      change 2*h.slotId (.inr (Y.sheet.slot i)) + 0 = _
      rw [Nat.add_zero,slotId,g,key,index]
      rfl
    obtain ⟨kind,owner,_⟩ := h.anchor_kind ((B.next Y).count_live used)
      ((B.next Y).scanned_anchor used) e
    exact ⟨r,Y.select_slot paired i read,kind,owner,(fresh.name J used).trans e.symm⟩
  rw [←rose Y]
  constructor
  · rintro ⟨r,mem,hit⟩
    have tag := (Claim.direct ((B.view ε).issued r (Y.available mem))).mp hit
    obtain ⟨q,eq,atRow⟩ := (Y.tagged paired p.val).mp ⟨r,mem,tag⟩
    obtain rfl : q = p := Subtype.ext eq
    exact atRow
  intro found
  obtain ⟨r,mem,tag⟩ := (Y.tagged paired p.val).mpr ⟨p,rfl,found⟩
  exact ⟨r,mem,(Claim.direct ((B.view ε).issued r (Y.available mem))).mpr tag⟩

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open UMP.HI.Face.Stair

/-- The labels read from an arbitrary previous or next sheet. The
selection of rows is always determined by the *new* ledger. -/
noncomputable def labels (A : h.Bag) (L : Ledger) (xs : List (Row n m)) :=
  A.proposal.filter (fun u => ∃ r ∈ xs, Claim h L r (h.group u))

theorem mem_labels :
    u ∈ labels A L xs ↔ u ∈ A.proposal ∧ ∃ r ∈ xs, Claim h L r (h.group u) :=
  mem_filter

theorem labels_sub (A : h.Bag) (L : Ledger) (xs : List (Row n m)) :
    labels A L xs ⊆ A.proposal := filter_subset _ _

@[simp] theorem labels_nil (A : h.Bag) (L : Ledger) : labels A L [] = ∅ := by
  ext
  simp [mem_labels]

theorem labels_cons (A : h.Bag) (L : Ledger) (r : Row n m) (xs : List (Row n m)) :
    labels A L (r::xs) = labels A L [r] ∪ labels A L xs := by
  ext
  simp [mem_labels,and_or_left]

theorem in_part : u ∈ part h.group A.proposal g ↔ u ∈ A.proposal ∧ h.group u = g :=
  Sheet.local_part (p := A.log)

theorem label_at (A : h.Bag) (hit : Claim h L r g) :
    labels A L [r] = part h.group A.proposal g := by
  ext u
  rw [mem_labels,in_part]
  simp only [List.mem_singleton,exists_eq_left]
  exact and_congr_right (fun _ => ⟨fun e => e.functional hit,fun e => e.symm ▸ hit⟩)

theorem labels_void (A : h.Bag) (off : ∀ g, ¬Claim h L r g) :
    labels A L [r] = ∅ := by
  ext
  simp [mem_labels,off]

theorem labels_disjoint (Y : (B.view ε).Day Z) (fresh : r ∉ xs)
    (sub : r::xs ⊆ sequenceOf Z (k+1)) (A : h.Bag) (L : Ledger) :
    Disjoint (labels A L [r]) (labels A L xs) := by
  apply Finset.disjoint_left.mpr
  intro u a b
  obtain ⟨_,x,hx,xh⟩ := mem_labels.mp a
  obtain rfl := List.mem_singleton.mp hx
  obtain ⟨_,y,hy,yh⟩ := mem_labels.mp b
  exact fresh ((Claim.one (sub List.mem_cons_self)
    (sub (List.mem_cons_of_mem _ hy)) xh yh Y).symm ▸ hy)

theorem labels_all (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (fresh : (B.next Y).LedgerOK ε L) (A : h.Bag) :
    u ∈ labels A L (sequenceOf Z (k+1)) ↔
      u ∈ A.proposal ∧ B.count (h.group u) < (B.next Y).count (h.group u) := by
  rw [mem_labels,touched Y paired fresh]

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open UMP.HI.Face.Stair

variable (Y : (B.view ε).Day Z)

theorem no_change (same : B.count (h.group u) = (B.next Y).count (h.group u)) :
    u ∈ B.proposal ↔ u ∈ (B.next Y).proposal := by
  rcases gid : h.group u with J|p <;> rw [gid] at same
  · suffices part h.group B.proposal (.inl J) =
        part h.group (B.next Y).proposal (.inl J) by
      have comp := congrArg (fun X => u ∈ X) this
      simpa only [in_part,gid,and_true,eq_self] using (iff_of_eq comp)
    rcases Nat.eq_zero_or_pos (B.count (.inl J)) with z|used
    · have other := same.symm.trans z
      rw [B.count_at] at z
      rw [(B.next Y).count_at] at other
      exact (card_eq_zero.mp z).trans (card_eq_zero.mp other).symm
    exact (B.anchor_at used).trans
      ((B.next Y).head_info (B.head_same Y.relabel.1 same.symm (B.head used))).2.symm
  rw [(h.group_loose _).mp gid,← B.direct_used,← (B.next Y).direct_used,same]

theorem difference (paired : Corridor.Paired (k+1) Z) (fresh : (B.next Y).LedgerOK ε L) :
    labels B L (sequenceOf Z (k+1)) ∆ labels (B.next Y) L (sequenceOf Z (k+1)) =
      B.proposal ∆ (B.next Y).proposal := by
  ext u
  rw [mem_symmDiff,labels_all Y paired fresh,labels_all Y paired fresh,mem_symmDiff]
  have le : B.count (h.group u) ≤ (B.next Y).count (h.group u) :=
    B.count_mono Y.relabel.1 _
  rcases le.eq_or_lt with same|lt
  · rw [no_change Y same]
    tauto
  simp [lt]

theorem vacant_before (Y : (B.view false).Day Z)
    (rise : B.count (h.group u) < (B.next Y).count (h.group u)) :
    u ∉ B.proposal := by
  obtain ⟨i,g⟩ := (rose Y _).mpr rise
  rcases gid : h.group u with J|p <;> rw [gid] at g
  · intro mem
    have used : 0 < (part h.group B.proposal (.inl J)).card :=
      card_pos.mpr ⟨u,in_part.mpr ⟨mem,gid⟩⟩
    rw [←B.count_at] at used
    exact ((B.authorized_day Y i).2 J g).1 ⟨used,.inl rfl⟩
  rw [(h.group_loose p).mp gid]
  exact ((B.next_direct Y p).mp ⟨i,g⟩).1

theorem short_card (Y : (B.view false).Day Z)
    (paired : Corridor.Paired (k+1) Z) (fresh : (B.next Y).LedgerOK false L) :
    labels B L (sequenceOf Z (k+1)) = ∅ ∧
    (labels (B.next Y) L (sequenceOf Z (k+1))).card = 2*k+1 := by
  constructor
  · apply eq_empty_of_forall_notMem
    intro u mem
    obtain ⟨x,y⟩ := (labels_all Y paired fresh _).mp mem
    exact vacant_before Y y x
  have sup : B.proposal ⊆ (B.next Y).proposal := by
    intro u mem
    exact (no_change Y ((B.count_mono Y.relabel.1 _).eq_or_lt.resolve_right
      (fun lt => vacant_before Y lt mem))).mp mem
  have eq : labels (B.next Y) L (sequenceOf Z (k+1)) =
      (B.next Y).proposal \ B.proposal := by
    ext u
    rw [labels_all Y paired fresh,mem_sdiff]
    exact and_congr_right (fun hit => ⟨vacant_before Y,fun off =>
      (B.count_mono Y.relabel.1 _).eq_or_lt.resolve_left
        (fun same => off ((no_change Y same).mpr hit))⟩)
  rw [eq,card_sdiff_of_subset sup,B.length,(B.next Y).length]
  change (B.days+1)*(2*k+1) - B.days*(2*k+1) = _
  rw [add_mul,one_mul,Nat.add_sub_cancel_left]

def units (ε : Bool) (days k : ℕ) := (2*(if ε then days else 0)+1)*(2*k+1)

theorem work_bound (paired : Corridor.Paired (k+1) Z) (fresh : (B.next Y).LedgerOK ε L) :
    (labels B L (sequenceOf Z (k+1))).card +
      (labels (B.next Y) L (sequenceOf Z (k+1))).card ≤ units ε B.days k := by
  cases ε
  · obtain ⟨l,r⟩ := short_card Y paired fresh
    simp [l,r,units]
  apply (Nat.add_le_add (card_le_card (labels_sub _ _ _))
    (card_le_card (labels_sub _ _ _))).trans
  rw [B.length,(B.next Y).length]
  change B.days*(2*k+1) + (B.days+1)*(2*k+1) ≤ (2*B.days+1)*(2*k+1)
  exact le_of_eq (by ring)

end GMP.Panels.Delta
