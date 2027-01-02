import NR53.InitLabPeriodRawKeys
import NR53.InitLabPeriodTier
import NR53.WideLabUpperLocalPair

/-! Real leaves have the keys and the physical addresses required by the postorder directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}

namespace Bound

theorem pair_at (w : localName root j i) (e : i ≠ j)
    (u : ∀ i, root i = root (Recording.label τ i))
    (h : Recording.label τ (root i) = Recording.label τ i)
    (a : ∃ k, ticket τ i k) (loc : Names (layout τ) b)
    (labels : ∀ i, name i.val = (sideName root (Recording.label τ) i).val) :
    Restitch.leafTag (ticket τ) (sideName root (Recording.label τ)) (tips m b name) j i := by
  obtain ⟨k,t⟩ := a
  have y := (visible u h).trans w.2.1
  have g : Recording.label τ j = Recording.label τ i := by rw [← w.2.1,h]
  have z : τ.name j = τ.name i := by simpa [Recording.label] using congrArg τ.name g
  change τ.name i = Sum.inl k at t
  have f := z.trans t
  refine ⟨((fibre root (label_id τ)).mpr g).trans y,y,k,?_,f⟩
  rw [tips_at loc]
  rcases τ.pairs i t with r|r
  · rw [← r,labels,y,ite_eq_right (fun v => e (Fin.ext v.symm))]
  have c : j = τ.fst (.inl k) := (τ.pairs j f).resolve_right
    (fun q => e (r.trans q.symm))
  rw [← c,labels,((fibre root (label_id τ)).mpr g).trans y,ite_eq_left rfl,r]

theorem names_at (g : Spin.Kept (tag x n).Known a o α π p s P B)
    (w : α.Pairs (localName root))
    (u : ∀ i, root i = root (Recording.label τ i))
    (h : ∀ i ∈ α.zone, Recording.label τ (root i) = Recording.label τ i)
    (l : ∀ i ∈ α.zone, ∃ k, ticket τ i k) (loc : Names (layout τ) b)
    (labels : ∀ i, name i.val = (sideName root (Recording.label τ) i).val) :
    α.Pairs (Restitch.leafTag (ticket τ) (sideName root (Recording.label τ))
      (tips m b name)) := by
  induction g with
  | void => trivial
  | pair ne =>
    exact pair_at w ne u (h _ (.inr rfl)) (l _ (.inr rfl)) loc labels
  | merge _ _ _ t v =>
    exact ⟨t w.1 (fun _ e => h _ (.inl e)) (fun _ e => l _ (.inl e)),
      v w.2 (fun _ e => h _ (.inr e)) (fun _ e => l _ (.inr e))⟩
  | raise _ _ _ _ _ _ _ _ _ _ _ v => exact v w h l
  | adjust _ _ _ v => exact v w h l

end Bound

/-! An untouched virtual leaf has no record in the comparison history. Only a raised wide group can be a previous pivot. -/
section
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

structure Status (x : Refill.File F) (o : ℕ) (j : Fin n) (L : Set (Fin n)) : Prop where
  tier : Tier 0 (rowBits n x.rows) (x.pile n o) L j
  flag : ∀ i ∈ L, favored x n i o ↔
    (i = j ∧ IndexStack.wide i L) ∧ 0 < (x.pile n o i).2.1
  mass : ∀ i ∈ L, Restitch.extent x n i o ≤ L.ncard
  exact_mass : ∀ i ∈ L, 0 < (x.pile n o i).2.1 → Restitch.extent x n i o = L.ncard

def StatusAt (x : Refill.File F) (o : ℕ) (α : Spin.Structure (Fin n)) :=
  ∀ i ∈ α.zone, Status x o (x.pin n o i) {k | α.together k i}

theorem Status.after (u : Status x o j L) (q : Disjoint L J)
    (z : (tag x n).Span o k J) (t : o ≤ k) : Status x k j L := by
  have h (i) (a : i ∈ L) : x.pile n k i = x.pile n o i :=
    congrArg (fun x => x.2.2) (Refill.after z t (Set.disjoint_left.mp q a))

  have e (i) (a : i ∈ L) : Restitch.extent x n i k = Restitch.extent x n i o :=
    extent_away t (fun _ y v w => Set.disjoint_left.mp q a (z.inside _ y v _ w))
  refine ⟨u.tier.change (fun _ p => Or.inl (by rw [h _ p])),?_,?_,?_⟩
  · intro i p
    rw [prior_flag z t (Set.disjoint_left.mp q p),u.flag _ p,h _ p]
  · exact fun i p => (e i p).trans_le (u.mass _ p)
  intro i p
  rw [e _ p,h _ p]
  exact u.exact_mass _ p

theorem StatusAt.merge (u : StatusAt x o α) (v : StatusAt x k β)
    (q : Disjoint α.zone β.zone) (z : (tag x n).Span o k β.zone) (t : o ≤ k) :
    StatusAt x k (.merge α β) := by
  rintro i (p|p)
  · have g : {w | (Spin.Structure.merge α β).together w i} = {w | α.together w i} := by
      ext w
      exact or_iff_left (fun y => Set.disjoint_left.mp q p (Spin.Structure.member y).2)
    have m : x.pin n k i = x.pin n o i := by
      simp only [File.pin,Refill.after z t (Set.disjoint_left.mp q p)]
    rw [g,m]
    exact (u _ p).after (q.mono_left (fun _ y => (Spin.Structure.member y).1)) z t
  have g : {w | (Spin.Structure.merge α β).together w i} = {w | β.together w i} := by
    ext w
    exact or_iff_right (fun y => Set.disjoint_left.mp q.symm p (Spin.Structure.member y).2)
  rw [g]
  exact v _ p

theorem component_eq (u : Division α f) (a : i ∈ α.zone) :
    {k | α.together k i} = Reader.part f (f i) := by
  ext k
  constructor
  · intro m
    exact (u.same _ (Spin.Structure.member m).1 _ a).mpr m
  intro m
  exact (u.same _ (u.closed (u.inside _ a) m) _ a).mp m

theorem StatusAt.part (u : StatusAt x o α) (t : Tops x E root π p o α B P f G)
    (r : j ∈ centers f α.zone) : Status x o j (Reader.part f j) := by
  have w := u j r.1
  rwa [(t.live r.1).pin,component_eq t.split r.1,r.2] at w

/-! The ordinary binder applies to a subforest containing only exposed leaves. -/
theorem flag_size (w : favored x n i o) : 0 < (x.pile n o i).2.1 := by
  induction o with
  | zero => exact False.elim w
  | succ o ih =>
    by_cases b : Selected x n o i
    · change (x.flags o).2.2.2.2 i.val = true at b
      change 0 < (x.write i.val o (x.cell i.val o)).2.2.2.1
      simp [File.write,b,Pile.add]
    rw [File.pile,skipped b]
    exact ih (by rwa [favored,ite_eq_right b] at w)

theorem ordinary_status {a₀ : Fin n → Fin m → Prop}
    {Q : Fin n → Recover.Tagged F (Fin n) (Fin m)}
    (q : Station x a₀ tip ν o α p P f Q) :
    StatusAt x o α := by
  intro i y
  rw [component_eq q.split y,(q.live y).pin]
  have e := q.part _ (q.split.inside _ y)
  refine ⟨ordered_tier e.bands 0,?_,fun _ u => (e.mass _ u).le,fun _ u _ => e.mass _ u⟩
  intro k a
  exact ⟨fun w => ⟨(e.flag _ a).mp w,flag_size w⟩,fun w => (e.flag _ a).mpr w.1⟩

theorem common_key (x : Refill.File F) (name : Mem ℕ) (i : Fin n) (o : ℕ) :
    favored (rekey x name) n i o = favored x n i o ∧
    Restitch.extent (rekey x name) n i o = Restitch.extent x n i o := by
  induction o with
  | zero => exact ⟨rfl,rfl⟩
  | succ o ih =>
    rw [favored,favored,ih.1,Restitch.extent,Restitch.extent,ih.2]
    exact ⟨rfl,rfl⟩

theorem StatusAt.revert_keys (u : StatusAt (rekey x name) o α)
    (k : ∀ i ∈ α.zone, name i.val = x.root i.val) : StatusAt x o α := by
  intro i y
  have r := u i y
  have f : (rekey x name).pin n o i = x.pin n o i := by
    simp only [File.pin,cell_eq (k _ y)]
  rw [f] at r
  have e (j : Fin n) (a : α.together j i) :
      (rekey x name).pile n o j = x.pile n o j := by
    rw [File.pile,File.pile,cell_eq (k _ (Spin.Structure.member a).1)]
  refine ⟨r.tier.change (fun _ a => Or.inl (by rw [e _ a])),?_,?_,?_⟩
  · intro j a
    rw [← (common_key x name j o).1,r.flag _ a,e _ a]
  · exact fun j a => (common_key x name j o).2.symm.trans_le (r.mass _ a)
  intro j a
  rw [← (common_key x name j o).2,← e _ a]
  exact r.exact_mass _ a

/-! A real subtree can be rebound at its current orientation while preserving all saved prices and the tape. -/
section

structure Spread (x : Refill.File F) (name : Mem ℕ) (τ : Reprice.Task (Ordinary.Name m S) n)
    (b : Addr) (root : Fin n → Fin n) : Prop where
  source : Names (layout τ) b
  labels : ∀ i, name i.val = (sideName root (Recording.label τ) i).val
  current : ∀ i, x.root i.val = (root i).val
  agree : ∀ i, root i = root (Recording.label τ i)
  priority : Restitch.Priority x n
  setup : Setup (rekey x name) m (tips m b name) (sideName root (Recording.label τ))

namespace Spread

variable (w : Spread x name τ b root)
include w

theorem linked (q : Upper.Kept (tag x n).Known a o X ρ π p s P B)
    (r : Refill.Labels root ρ X) : Restitch.saturated (sideName root (Recording.label τ)) X.zone := by
  intro i u j e
  exact (linked_upper q r).1 _ u _ ((restore w.agree (label_id τ) j).trans
    ((congrArg root e).trans (restore w.agree (label_id τ) i).symm))

theorem align (h : Recording.label τ (root i) = Recording.label τ i) :
    name i.val = x.root i.val := by
  rw [w.labels,w.current,visible w.agree h]

theorem real_station (q : Orders x a o α π p s P B)
    (r : α.Pairs (localName root))
    (v : ∀ i ∈ α.zone, Recording.label τ (root i) = Recording.label τ i)
    (active : ∀ i ∈ α.zone, ∃ k, ticket τ i k)
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (fresh : (tag x n).Fresh o α.zone) :
    ∃ f Q, Station (rekey x name) (ticket τ) (tips m b name)
      (sideName root (Recording.label τ)) (o+α.nodes) α p P f Q :=
  Restitch.place w.setup q (names_at q.kept r w.agree v active w.source w.labels) base paint fresh

theorem real_status (q : Orders x a o α π p s P B)
    (r : α.Pairs (localName root))
    (v : ∀ i ∈ α.zone, Recording.label τ (root i) = Recording.label τ i)
    (active : ∀ i ∈ α.zone, ∃ k, ticket τ i k)
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (fresh : (tag x n).Fresh o α.zone) :
    StatusAt x (o+α.nodes) α := by
  obtain ⟨_,_,e⟩ := w.real_station q r v active base paint fresh
  exact (ordinary_status e).revert_keys (fun _ h => w.align (v _ h))

end Spread

end

/-! Every routed region containing no virtual axes expands verbatim into an ordinary routed region. -/
theorem collapse (w : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks)
    a o X ρ π p s P B) (l : Refill.Labels root ρ X) (e : X.FitsLeaves π s)
    (u : Disjoint X.zone X.hidden) :
    X.full.nodes = X.nodes ∧ X.full.Pairs (localName root) ∧ X.full.EvenFees π ∧
      Orders x a o X.full π p s P B := by
  induction w with
  | real w => exact ⟨rfl,l,e,w⟩
  | cut _ pin => exact (Set.disjoint_left.mp u pin pin).elim
  | merge _ _ sep m k =>
    obtain ⟨t,α,b,c⟩ := m l.1 e.1 (u.mono Set.subset_union_left Set.subset_union_left)
    obtain ⟨t',α',b',c'⟩ := k l.2 e.2 (u.mono Set.subset_union_right Set.subset_union_right)
    exact ⟨congrArg₂ (· + ·) t t',⟨α,α'⟩,⟨b,b'⟩,.merge c (t.symm ▸ c') sep⟩
  | raise _ pos held allow legal off cross sm range all entry data m =>
    obtain ⟨t,g,b,h⟩ := m l e u
    exact ⟨congrArg (·+1) t,g,b,.raise h pos held allow legal off cross sm range all
      (t.symm ▸ entry) (t.symm ▸ data)⟩
  | adjust _ odd y m =>
    obtain ⟨t,g,b,h⟩ := m (l.congr (fun _ z => (y _ z).2.2.2.symm))
      (e.congr (fun _ z => ⟨(y _ z).1.symm,(y _ z).2.2.1.symm⟩)) u
    exact ⟨t,g,b.congr (fun _ z => (y _ z).1),.adjust h odd (fun _ z => ⟨(y _ z).1,(y _ z).2.1,(y _ z).2.2.1⟩)⟩

/-! An ordinary record carries the full routed subtree with its local prices at the instant it was emitted. -/
def Record (x : Refill.File F) (root : Fin n → Fin n) (E : Matrix (Fin n) (Fin n) F)
    (k : ℕ) (L : Set (Fin n)) :=
  ∃ (o : ℕ) (a : Bool) (α : Spin.Structure (Fin n)), ∃ l π p s P B,
    Orders x a o (.stretchBy l α) π p s P B ∧
    o + α.nodes = k ∧ α.zone = L ∧ α.Pairs (localName root) ∧ α.EvenFees π ∧
    (∀ i ∈ L, π i = x.table.2 i.val) ∧
    (∀ i ∈ L, s i = tones n x.rows i) ∧
    (tag x n).Fresh o L ∧ FitsInside (.stretchBy l α) B E

theorem record_real (q : Orders x a o α π p s P B)
    (label : α.Pairs (localName root)) (even : α.EvenFees π)
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α B E)
    (u : o ≤ k) (h : k < o + α.nodes)
    (m : ∀ i, Selected x n k i ↔ i ∈ L) :
    Record x root E k L := by
  induction q with
  | void => exact ((Nat.not_lt_of_ge u) h).elim
  | pair => exact ((Nat.not_lt_of_ge u) h).elim

  | @merge o α β π p s P₀ P₁ A₀ A₁ c d sep l r =>
    obtain ⟨y,z⟩ := fits.join c.kept.taped.built.confined d.kept.taped.built.confined sep
    rw [Spin.Structure.nodes,← Nat.add_assoc] at h
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact l label.1 even.1 (fun _ v => base _ (.inl v)) (fun _ v => paint _ (.inl v))
        (clean.sub Set.subset_union_left) y u t
    exact r label.2 even.2 (fun _ v => base _ (.inr v)) (fun _ v => paint _ (.inr v))
      (clean.next sep c.kept.taped.span) z t h
  | @raise o α π p s P₀ A₀ l j v hj A c pos held allow legal off cross sm range all entry data ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with t|t
    · subst k
      have zone : L = α.zone := Set.ext fun i => (m i).symm.trans (entry.area i)
      subst L
      exact ⟨_,_,_,_,_,_,_,_,_,.raise c pos held allow legal off cross sm range all entry data,
        rfl,rfl,label,even,base,paint,clean,fits⟩
    exact ih label even base paint clean (fits.down c.kept.taped.built cross) u t
  | adjust _ _ y v =>
    exact v label (even.congr (fun _ z => (y _ z).1.symm))
      (fun _ z => (y _ z).1.trans (base _ z))
      (fun _ z => (y _ z).2.2.trans (paint _ z)) clean fits u h

end Bound
end

end NR53.Branched.Rescan.Period
