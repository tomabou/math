import NR53.RestartEmbed
import NR53.ShrinkRead
import NR53.RestartAligned

/-! Reassemble a labeled package from the physical tableau and postorder archive. The top operator is the one returned by restriction of the recorded calculation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
section
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

def arrange (x : Shrink F) (v : Addr) (c : Mem F) : Package F :=
  ((x.bundle,v.2.1),v,c)

structure Placed (τ : Reprice.Task (Ordinary.Name p S) m) (a : Layout p S n)
    (e : Fin m ↪ Fin n) (x : Shrink F) (v : Addr) (c : Mem F) : Prop where
  maps : Maps τ a e
  assigned : Assign x.1 e (leafBits n x.2.1)
  names : Names (layout τ) v
  mark : Marks τ c
  head : ∀ i, v.2.1 i.val = (Recording.label τ i).val
  light : ∀ i, (Units τ i).val < x.rows
  uniform : UniformGate τ x.rows

set_option maxHeartbeats 1000000 in
theorem Placed.bridge {v₀ : Addr} (z : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (u : Holds A w L J S a d v₀ l x.2.1) (b : Archived a α q x.2.1 true x.2.2)
    (y : Twin a (shades n x.2.1)) :
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      γ.nodes = α.nodes := by
  obtain ⟨C,s,basis,r,_⟩ := u.form
  obtain ⟨P₀,A₀,H,g,h,j,k⟩ := b.stored
  have w₀ : leafBits n x.2.1 = s := funext r.color
  subst s
  rw [same_board r] at k
  have a' := z.assigned
  obtain ⟨β,Q,D,f,v',d₀,a₁⟩ := a'.rebuild r (z.maps.includes b.sites) g b.length j k
  have area := z.maps.zone f b.sites
  have legs := z.maps.ends b.sites g.taped.built f
  obtain ⟨γ,Q₂,g',t',e',_⟩ := v'.orient legs (Refill.odd _ _)
  have s' : γ.nodes = α.nodes := g'.nodes.trans f.nodes
  have x₀ : topForm (H.pull (incl F e)) D = C.submatrix e e :=
    (d₀.physical H).trans (congrArg (fun X => Matrix.submatrix X e e) k)
  have r' := a'.board r
  rw [a'.rows_first] at r'
  refine ⟨γ,Q₂,D,H.pull (incl F e),⟨a'.bound,g'.zone.trans area,z.head,e',t',
    b.length.trans s'.symm,a₁,?_,?_,g'.blank (f.blank j),z.light,z.names,z.mark,
    u.mask,?_,z.uniform,?_,?_,same_rate a' z.maps u.cost,t⟩,s'⟩
  · intro i w
    have m : e i ∉ α.zone := f.mem.not.mp (area.symm ▸ w)
    change q (e i) = leafFees _ x.table i
    rw [a'.fees]
    exact b.other _ m
  · change Wedge.Legal (q ∘ e) (tones m x.rows) (H.pull (incl F e))
    rw [← ztones a']
    exact Spin.Crop.legal e h
  · rw [x₀]
    exact r'
  · change Twin (layout τ) (tones m x.rows)
    rw [← ztones a']
    exact z.maps.twin y
  · rw [x₀]
    exact z.maps.basis basis

end

/-! Two row-by-width loops, a width loop, one root pointer replacement, and the postorder scan. No entry of a rectangular block is treated as an aggregate scalar. -/
section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}

/-! A single charged program projects and rebuilds the search arrays. Its input contains the two coordinate maps and ordinary numeric addresses. -/
abbrev Copy (F : Type) := Shrink F × Addr × Mem F

def package (t : Copy F) := arrange t.1 t.2.1 t.2.2

end

end

/-! Two enumerations build the row prefix and the remaining columns. A reverse scan gives an inverse lookup for every retained coordinate. -/
section
open Finset Matrix Skew Ordinary
variable {n m k j d : ℕ} {w s v : Mem Bool} {a b : Ids}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

def concat (a b : Ids) : Ids :=
  (a.1+b.1,tab 0 (a.1+b.1) (fun i => if i < a.1 then a.2 i else b.2 (i-a.1)))

def divide (w s : Mem Bool) (n : ℕ) :=
  (enumerate (fun i => w i && s i) n,enumerate (fun i => w i && !s i) n)

def joint (l : Ids × Ids) := concat l.1 l.2

def ranks (l : Ids × Ids) : Addresses :=
  (((joint l).1,l.1.1),(joint l).2,invIds (joint l))

def sort (w s : Mem Bool) (n : ℕ) := ranks (divide w s n)

theorem concat_at (a b : Ids) (e : j < a.1 + b.1) :
    (concat a b).2 j = if j < a.1 then a.2 j else b.2 (j-a.1) :=
  by simp only [concat,tab_in _ _ e]

theorem left_at (b : Ids) (e : j < a.1) : (concat a b).2 j = a.2 j := by
  rw [concat_at _ _ (by omega),ite_eq_left e]

theorem right_at (a : Ids) (e : j < b.1) : (concat a b).2 (a.1+j) = b.2 j := by
  rw [concat_at _ _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem full_row (u : Lists (fun i => w i && s i) n a)
    (z : Lists (fun i => w i && !s i) n b) (t : j < (concat a b).1) :
    (concat a b).2 j < n ∧ w ((concat a b).2 j) ∧ (j < a.1 ↔ s ((concat a b).2 j) = true) := by
  by_cases e : j < a.1
  · rw [left_at b e]
    obtain ⟨r,h⟩ := u.valid _ e
    exact ⟨r,(Bool.and_eq_true _ _).mp h |>.1,iff_of_true e ((Bool.and_eq_true _ _).mp h).2⟩
  change j < a.1+b.1 at t
  rw [concat_at _ _ t,ite_eq_right e]
  obtain ⟨r,h⟩ := z.valid (j-a.1) (by omega)
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨r,h.1,iff_of_false e (by simp [h.2])⟩

theorem full_list (u : Lists (fun i => w i && s i) n a)
    (z : Lists (fun i => w i && !s i) n b) : Lists w n (concat a b) := by
  refine ⟨fun i h => ⟨(full_row u z h).1,(full_row u z h).2.1⟩,?_,?_⟩
  · intro j d q
    by_cases e : s j
    · obtain ⟨i,h,g⟩ := u.all _ d (by simp [q,e])
      exact ⟨_,lt_of_lt_of_le h (Nat.le_add_right _ _),(left_at b h).trans g⟩
    obtain ⟨i,h,g⟩ := z.all _ d (by simp [q,e])
    exact ⟨a.1+i,Nat.add_lt_add_left h _,(right_at a h).trans g⟩
  intro i y j t h
  have m : i < a.1 ↔ j < a.1 := by rw [(full_row u z y).2.2,(full_row u z t).2.2,h]
  by_cases e : i < a.1
  · rw [left_at b e,left_at b (m.mp e)] at h
    exact u.inject _ e _ (m.mp e) h
  change i < a.1+b.1 at y
  change j < a.1+b.1 at t
  rw [concat_at _ _ y,concat_at _ _ t,ite_eq_right e,ite_eq_right (mt m.mpr e)] at h
  have g := z.inject (i-a.1) (by omega) (j-a.1) (by omega) h
  omega

theorem back (u : Lists w n a) (e : j < a.1) : invIds a (a.2 j) = j := by
  obtain ⟨h,r⟩ := Refine.last_mem a.2 e
  exact u.inject _ h _ e r

/-! Both directions of the compacted address translation, including the empty mask, with the exact image of the embedding. -/
theorem sorted (w s : Mem Bool) (n : ℕ) :
    ∃ e : Fin (sort w s n).1.1 ↪ Fin n, Assign (sort w s n) e (fun i => s i.val) ∧
      ∀ i : Fin n, i ∈ Set.range e ↔ w i.val = true := by
  let x := divide w s n
  let a := joint x
  have h : Lists (fun i => w i && s i) n x.1 := enumerate_spec _ _
  have g : Lists (fun i => w i && !s i) n x.2 := enumerate_spec _ _
  have c : Lists w n a := full_list h g
  let e : Fin a.1 ↪ Fin n := ⟨fun i => ⟨_,(c.valid _ i.isLt).1⟩,fun i j h =>
    Fin.ext (c.inject _ i.isLt _ j.isLt (congrArg Fin.val h))⟩
  refine ⟨e,⟨rfl,Nat.le_add_right _ _,fun _ => rfl,fun i => back c i.isLt,
    fun i => (full_row h g i.isLt).2.2⟩,?_⟩
  intro i
  constructor
  · rintro ⟨j,rfl⟩
    exact (c.valid _ j.isLt).2
  intro y
  obtain ⟨j,t,b⟩ := c.all _ i.isLt y
  exact ⟨⟨j,t⟩,Fin.ext b⟩

theorem sort_bound (w s : Mem Bool) (n : ℕ) : (sort w s n).1.1 ≤ n := by
  obtain ⟨e,_⟩ := sorted w s n
  simpa using Fintype.card_le_of_injective e e.injective

abbrev Flags := ℕ × Mem Bool × Mem Bool
def packed (x : Flags) := sort x.2.1 x.2.2 x.1

theorem pay_divide (v : ι → Flags) (h : Budget T) (d : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => divide (v i).2.1 (v i).2.2 (v i).1) T := by
  have x := Fixed.var (F:=F) (X:=Flags)
  have y := Fixed.var (F:=F) (X:=Flags × ℕ)
  have g := y.fst.snd.fst.get y.snd
  have u := y.fst.snd.snd.get y.snd
  exact (x.fst.enumerate (g.both u) v h d).pair (x.fst.enumerate (g.both u.neg) v h d)

theorem pay_ranks (v : ι → Ids × Ids) (h : Budget T)
    (d : ∀ i, (↑(joint (v i)).1:ℝ) ≤ T i) : Paid F v (fun i => ranks (v i)) T := by
  have x := Fixed.var (F:=F) (X:=Ids × Ids)
  have y := Fixed.var (F:=F) (X:=(Ids × Ids) × ℕ)
  have m := x.fst.fst.inc x.snd.fst
  have a := y.fst.fst.fst
  have r := (y.snd.lt a).by_test (y.fst.fst.snd.get y.snd)
    (y.fst.snd.snd.get (y.snd.dec a))
  have z : Paid F v (fun i => joint (v i)) T :=
    (m.paid v h).pair (m.payTab (.num 0) r v h d)
  exact (z.fst.pair (x.fst.fst.paid v h)).pair (z.snd.pair (z.seq (paid_inv _ h d)))

theorem pay_sort (v : ι → Flags) (h : Budget T) (d : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => packed (v i)) T :=
  (pay_divide v h d).seq (pay_ranks _ h (fun i => le_trans
    (Nat.cast_le.mpr (sort_bound _ _ _)) (d i)))

end

/-! Mark the four kinds of retained coordinates by scalar array writes. Old physical pointers supply the auxiliary partner of each remaining unit. -/
section
open Finset Matrix Skew Ordinary Phys
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {S T : Selection r} {a : Layout p S n}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p} {L : Prices r h}
  {τ : Reprice.Task (Name p S) m} {e : Fin m ↪ Fin n}
  {f : Name p S × Bool ↪ Fin n} {i j : Fin n}
  {v : Addr} {s : Mem Bool} {l : Answer}

abbrev Labels := (ℕ × ℕ × ℕ) × Addr × Mem ℕ × Mem Bool
abbrev Tags := Mem Bool × Mem Bool × Mem Bool × Mem Bool

namespace Labels
variable (z : Labels)
abbrev size := z.1.1
abbrev pairs := z.1.2.1
abbrev rows := z.1.2.2
abbrev loc := z.2.1
abbrev head := z.2.2.1
abbrev live := z.2.2.2

def tags : Tags :=
  (scatter z.loc.1 (fun _ => true) z.pairs,scatter (addr2 z.pairs z.loc) (fun _ => true) z.pairs,
    scatter z.loc.2.2 z.live z.rows,
    scatter (tab 0 z.rows (fun i => z.head (z.loc.2.2 i))) z.live z.rows)

def unionAt (n : ℕ) (t : Tags) :=
  tab false n (fun i => t.1 i || t.2.1 i || t.2.2.1 i || t.2.2.2 i)

def includeAt := unionAt z.size z.tags
def ids (s : Mem Bool) := sort z.includeAt s z.size
def width (s : Mem Bool) := (z.ids s).1.1
def rename (s : Mem Bool) := (z.ids s).2.2
def lookup (s : Mem Bool) := (z.ids s).2.1

def old (i : ℕ) :=
  if z.tags.1 i then z.loc.2.1 i else if z.tags.2.2.1 i then z.head i else i

def output (s : Mem Bool) : Addr :=
  (tab 0 z.pairs (fun i => z.rename s (z.loc.1 i)),
    tab 0 (z.width s) (fun i => z.rename s (z.old (z.lookup s i))),
    tab 0 z.rows (fun i => z.rename s (z.loc.2.2 i)))

def signal (F : Type) [Field F] (s : Mem Bool) : Mem F :=
  tab 0 (z.width s) fun i => if z.tags.2.2.2 (z.lookup s i) then 1 else 0

end Labels

structure Locates (z : Labels) (a : Layout p S n) (f : Name p S × Bool ↪ Fin n) : Prop where
  size : z.size = n
  pairs : z.pairs = p
  rows : z.rows = r
  loc : Names a z.loc
  live : ∀ j : Fin r, z.live j.val = true ↔ j ∈ S
  label : ∀ i b, f (.inl i,b) = a.leg (i,b)
  unit : ∀ j, f (.inr j,false) = a.unit j
  dummy : ∀ j, z.head (a.unit j).val = (f (.inr j,true)).val

variable {z : Labels}
namespace Locates
variable (u : Locates z a f)
include u

theorem first (i : Fin n) :
    z.tags.1 i.val = true ↔ ∃ j : Fin p, i = f (.inl j,false) := by
  change scatter _ _ z.pairs i.val = _ ↔ _
  rw [scatter_spec,u.pairs]
  exact ⟨fun ⟨j,t,_,e⟩ => ⟨⟨j,t⟩,Fin.ext (e.symm.trans ((u.loc.tip ⟨j,t⟩).trans
    (congrArg Fin.val (u.label _ _).symm)))⟩,
    by rintro ⟨j,rfl⟩;exact ⟨_,j.isLt,rfl,(u.loc.tip _).trans (congrArg Fin.val (u.label _ _).symm)⟩⟩

theorem second (i : Fin n) :
    z.tags.2.1 i.val = true ↔ ∃ j : Fin p, i = f (.inl j,true) := by
  change scatter (addr2 z.pairs z.loc) _ z.pairs i.val = _ ↔ _
  rw [scatter_spec,u.pairs]
  have h (j : Fin p) : addr2 p z.loc j.val = (f (.inl j,true)).val := by
    rw [addr2,tab_in _ _ j.isLt,u.loc.other,u.label]
  exact ⟨fun ⟨j,t,_,e⟩ => ⟨⟨j,t⟩,Fin.ext (e.symm.trans (h ⟨j,t⟩))⟩,
    by rintro ⟨j,rfl⟩; exact ⟨_,j.isLt,rfl,h _⟩⟩

theorem solo (i : Fin n) :
    z.tags.2.2.1 i.val = true ↔ ∃ j : ↥S, i = f (.inr j,false) := by
  change scatter _ z.live z.rows i.val = _ ↔ _
  rw [scatter_spec,u.rows]
  have h (j : ↥S) : z.loc.2.2 j.val.val = (f (.inr j,false)).val :=
    (u.loc.one _).trans (congrArg Fin.val (u.unit _).symm)
  exact ⟨fun ⟨j,t,q,e⟩ => ⟨⟨_,(u.live ⟨j,t⟩).mp q⟩,Fin.ext (e.symm.trans (h ⟨_,(u.live ⟨j,t⟩).mp q⟩))⟩,
    by rintro ⟨j,rfl⟩; exact ⟨_,j.val.isLt,(u.live _).mpr j.property,h _⟩⟩

theorem last (i : Fin n) :
    z.tags.2.2.2 i.val = true ↔ ∃ j : ↥S, i = f (.inr j,true) := by
  let t := tab 0 r (fun i => z.head (z.loc.2.2 i))
  change scatter (tab 0 z.rows (fun i => z.head (z.loc.2.2 i))) z.live z.rows i.val = _ ↔ _
  rw [scatter_spec,u.rows]
  have h (j : ↥S) : t j.val.val = (f (.inr j,true)).val := by
    rw [show t _ = _ from tab_in _ (fun i => z.head (z.loc.2.2 i)) j.val.isLt,u.loc.one,u.dummy]
  exact ⟨fun ⟨j,k,q,e⟩ => ⟨⟨_,(u.live ⟨j,k⟩).mp q⟩,Fin.ext (e.symm.trans (h ⟨_,(u.live ⟨j,k⟩).mp q⟩))⟩,
    by rintro ⟨j,rfl⟩; exact ⟨_,j.val.isLt,(u.live _).mpr j.property,h _⟩⟩

end Locates

end

end NR53.Branched.Restart
