import NR53.FileMaskFill
import NR53.FilePlanData

/-! The target set consists of exactly the flagged new key and the transferred flagged source positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset

section
variable {S T U V : Finset ℕ} {a b c e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}

section
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}

theorem Plan.Valid.targets_iff (d : P.Valid H S a h) (u : Registers H T M) :
    b ∈ targets P M bit (P.length+1) ↔
      (bit = true ∧ b = fresh S a h) ∨ ∃ x ∈ strip S a h, x ∈ T ∧ move S a h x = b := by
  simp only [targets,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨j,⟨m,t⟩,rfl⟩
    rcases (Nat.le_of_lt_succ m).eq_or_lt with rfl|l
    · rw [payload,ite_eq_left rfl] at t
      exact .inl ⟨t,d.extra⟩
    rw [payload,ite_eq_right l.ne,u.marked] at t
    exact .inr ⟨_,d.old_mem l,t,(d.new l).symm⟩
  rintro (⟨e,rfl⟩|⟨x,m,z,rfl⟩)
  · exact ⟨P.length,⟨by omega,by simp [payload,e]⟩,d.extra⟩
  obtain ⟨j,l,rfl⟩ := d.in_strip m
  refine ⟨j,⟨by omega,?_⟩,d.new l⟩
  rwa [payload,ite_eq_right l.ne,u.marked]

theorem repaint_iff :
    b ∈ repaint S a h T bit ↔ (bit = true ∧ b = fresh S a h) ∨ ∃ x ∈ T, move S a h x = b := by
  cases bit <;> simp [repaint]

theorem Plan.Valid.mask (d : P.Valid H S a h) (u : Registers H T M) (m : T ⊆ S) (bit : Bool) :
    Registers H (repaint S a h T bit) (transport P M bit) := by
  have e : repaint S a h T bit = T \ strip S a h ∪ targets P M bit (P.length+1) := by
    ext b
    rw [repaint_iff,mem_union,mem_sdiff,d.targets_iff u]
    constructor
    · rintro (t|⟨x,l,rfl⟩)
      · exact .inr (.inl t)
      by_cases v : x ∈ strip S a h
      · exact .inr (.inr ⟨x,v,l,rfl⟩)
      have q : idx x h ≠ idx a h := fun y => v (mem_block.mpr ⟨m l,y⟩)
      rw [move,ite_eq_right q]
      exact .inl ⟨l,v⟩
    rintro (⟨l,v⟩|t|⟨x,_,z,rfl⟩)
    · have q : idx b h ≠ idx a h := fun y => v (mem_block.mpr ⟨m l,y⟩)
      exact .inr ⟨b,l,ite_eq_right q⟩
    · exact .inl t
    exact .inr ⟨x,z,rfl⟩
  rw [e];exact d.transported u bit

/-! The all-leaf index is a special case of flag relocation. Its final support is calculated exactly. -/
theorem refile_eq (l : #(strip S a h) < limit h) :
    refile S a h = insert (fresh S a h) (S.image (move S a h)) := by
  symm
  apply eq_of_subset_of_card_le
  · refine insert_subset (fresh_mem ..) ?_
    intro b u
    obtain ⟨x,m,rfl⟩ := mem_image.mp u
    exact move_mem m a h
  have e : fresh S a h ∉ S.image (move S a h) := by
    rintro z
    obtain ⟨b,m,t⟩ := mem_image.mp z
    exact move_fresh l m t
  rw [card_insert_of_notMem e,card_image_of_injOn (move_mono l).injOn,refile_card l]

theorem Plan.Valid.full (d : P.Valid H S a h) (u : Registers H S M) :
    Registers H (refile S a h) (transport P M true) := by
  rw [refile_eq d.room]
  exact d.mask u (Subset.refl S) true

/-! The per-item cost covers the original source lookup and the update path for a single counted index. -/
section
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}

def line (P : Plan) := P.2.1.1 + logFactor P.capacity + 1
def bill (P : Plan) := (P.length+1)*line P

theorem line_pos (P : Plan) : 0 < line P := Nat.succ_pos _
theorem bill_pos (P : Plan) : 0 < bill P :=
  Nat.mul_pos (Nat.succ_pos _) (line_pos _)

theorem line_budget (p : I → Plan) : Budget (fun i => (line (p i):ℝ)) :=
  fun i => by change (1:ℝ) ≤ (line (p i):ℝ); exact_mod_cast (show 1 ≤ line (p i) from line_pos (p i))

theorem bill_budget (p : I → Plan) : Budget (fun i => (bill (p i):ℝ)) :=
  fun i => by change (1:ℝ) ≤ (bill (p i):ℝ); exact_mod_cast (show 1 ≤ bill (p i) from bill_pos (p i))

theorem line_log (P : Plan) : logFactor P.capacity ≤ line P := by
  unfold line
  omega

theorem line_steps (P : Plan) : P.2.1.1 ≤ line P := by
  unfold line
  omega

theorem log_slots (H : ℕ) : logFactor (2^H) ≤ H+2 := by
  unfold logFactor
  have z : 2^H+2 ≤ (2:ℕ)^(H+2) := by
    rw [pow_add]
    have l : 0 < (2:ℕ)^H := by positivity
    omega
  exact (Nat.log_mono_right z).trans_eq (Nat.log_pow (by decide) _)

theorem Plan.Valid.line_bound (d : P.Valid H S a h) : line P ≤ 3*(H+1) := by
  have z := log_slots H
  unfold line
  rw [d.cap]
  obtain ⟨_,_,_,u,rfl⟩ := d
  dsimp only
  have y := u.bound
  omega

theorem Plan.Valid.bill_bound (d : P.Valid H S a h) :
    bill P ≤ (#(strip S a h)+1)*(3*(H+1)) := by
  rw [bill,d.len]
  exact Nat.mul_le_mul_left _ d.line_bound

/-! Each plan entry is accessed through the charged selector. Writes use the single-cell update program on a tournament board. -/
theorem line_write (p : Fixed F p₀) (b : Fixed F B₀)
    {j : I → ℕ} (r : Paid F e₀ j (fun i => (line (p₀ (e₀ i)):ℝ))) (y : ℕ) :
    Paid F e₀ (fun i => update (p₀ (e₀ i)).capacity (B₀ (e₀ i)) (j i) y)
      (fun i => (line (p₀ (e₀ i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  exact (Paid.input.pair r).seq (paid_update (v.fst.seq p).fst.snd (v.fst.seq b)
    v.snd (.num y) _ (line_budget _) (fun i => Nat.cast_le.mpr (line_log _)))

theorem line_origin (p : Fixed F p₀) (j : Fixed F j₀) (x : I → X) :
    Paid F x (fun i => (p₀ (x i)).origin (j₀ (x i))) (fun i => (line (p₀ (x i)):ℝ)) :=
  paid_origin p j (line_budget _) (fun _ => Nat.cast_le.mpr (line_steps _))

theorem line_payload (p : Fixed F p₀) (b : Fixed F B₀) (v : Fixed F v₀)
    (j : Fixed F j₀) (x : I → X) :
    Paid F x (fun i => payload (p₀ (x i)) (B₀ (x i)) (v₀ (x i)) (j₀ (x i)))
      (fun i => (line (p₀ (x i)):ℝ)) := by
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have c := (((u.fst.seq b).get (.num 0)).get u.snd).snd.snd.fst
  exact (Paid.input.pair (line_origin p j x)).thenFixed
    (Fixed.by_test ((u.fst.seq j).eq (fixed_length (u.fst.seq p)))
      (u.fst.seq v) ((Fixed.num 0).lt c)) (line_budget _)

theorem line_paint (p : Fixed F p₀) (b : Fixed F B₀) (v : Fixed F v₀)
    (j : Fixed F j₀) {C : X → Board} (c : Fixed F C) (x : I → X) :
    Paid F x (fun i => paint (p₀ (x i)) (B₀ (x i)) (v₀ (x i)) (j₀ (x i)) (C (x i)))
      (fun i => (line (p₀ (x i)):ℝ)) := by
  have h := line_budget (fun i => p₀ (x i))
  have a := (fixed_slot p j).paid x h
  have u := line_write p c a 1
  have r := Fixed.var (F:=F) (X:=Bool × Board × Board)
  exact ((line_payload p b v j x).pair (u.pair (c.paid x h))).thenFixed
    (r.fst.branch r.snd.fst r.snd.snd) h

/-! A relocation scan charges a full line budget for every entry, including lookup and loop control. -/
theorem pay_lines {Y : Type} (step : X → ℕ → Y → Y)
    {f : X → Y} (n : Fixed F i₀) (x : I → X)
    (l : ∀ t, i₀ t ≤ (p₀ t).length+1)
    (init : Paid F x (fun i => f (x i)) (fun i => (bill (p₀ (x i)):ℝ)))
    (u : Paid F id (fun y : (X × ℕ) × Y => step y.1.1 y.1.2 y.2)
      (fun y => (line (p₀ y.1.1):ℝ))) :
    Paid F x (fun i => scan (f (x i)) (step (x i)) (i₀ (x i)))
      (fun i => (bill (p₀ (x i)):ℝ)) := by
  let s := fun i => scan (f (x i)) (step (x i))
  let p := fun i => p₀ (x i)
  let r := fun i => i₀ (x i)
  have h := bill_budget p
  apply Paid.loop (s:=s) (n:=r) h (line_budget p) 1 _ (n.paid x h) init
  · exact u.pull (fun j : Tick r => ((x j.1,j.2.val),s j.1 j.2.val))
  intro i
  rw [Nat.cast_one,one_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (l _))

/-! Transport any counted mask with two passes. The proof charges both passes, even when many of its bits are false. -/
theorem paid_clear_mask (p : Fixed F p₀) (b : Fixed F B₀) (x : I → X) :
    Paid F x (fun i => cleared (p₀ (x i)) (B₀ (x i)) (p₀ (x i)).length)
      (fun i => (bill (p₀ (x i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Board)
  have q := v.fst.fst.seq p
  refine pay_lines (p₀:=p₀) (f:=B₀)
    (fun t j M => update (p₀ t).capacity M ((p₀ t).origin j) 0)
    (fixed_length p) x (fun _ => Nat.le_succ _) (b.paid x (bill_budget _)) ?_
  exact line_write q v.snd (line_origin q v.fst.snd id) 0

theorem paid_transport (p : Fixed F p₀) (b : Fixed F B₀) (r : Fixed F v₀) (x : I → X) :
    Paid F x (fun i => transport (p₀ (x i)) (B₀ (x i)) (v₀ (x i)))
      (fun i => (bill (p₀ (x i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Board)
  have q := v.fst.fst
  refine pay_lines (p₀:=p₀) (f:=fun t => cleared (p₀ t) (B₀ t) (p₀ t).length)
    (fun t => paint (p₀ t) (B₀ t) (v₀ t))
    ((fixed_length p).inc (.num 1)) x (fun _ => le_rfl) (paid_clear_mask p b x) ?_
  exact line_paint (q.seq p) (q.seq b) (q.seq r) v.fst.snd v.snd id

end

end

/-! Permanent handle to slot and inverse slot to handle. Indices outside the represented finite sets need no initialization. -/
section
variable {Q R : Mem ℕ} {f₀ g₀ : X → Mem ℕ}

structure Links (D S : Finset ℕ) (Q R : Mem ℕ) : Prop where
  forward : ∀ x ∈ D, Q x ∈ S ∧ R (Q x) = x
  reverse : ∀ b ∈ S, R b ∈ D ∧ Q (R b) = b

variable {D : Finset ℕ}
theorem Links.qinj (e : Links D S Q R) : Set.InjOn Q D :=
  fun x h y k a => (e.forward x h).2.symm.trans ((congrArg R a).trans (e.forward y k).2)
theorem Links.rinj (e : Links D S Q R) : Set.InjOn R S :=
  fun x h y k a => (e.reverse x h).2.symm.trans ((congrArg Q a).trans (e.reverse y k).2)

theorem Links.card (e : Links D S Q R) : #D = #S :=
  le_antisymm (card_le_card_of_injOn Q (fun i h => (e.forward i h).1) e.qinj)
    (card_le_card_of_injOn R (fun i h => (e.reverse i h).1) e.rinj)

def item (P : Plan) (R : Mem ℕ) (u j : ℕ) :=
  if j = P.length then u else R (P.origin j)
def patch (Q : Mem ℕ) (g f : ℕ → ℕ) :=
  scan Q (fun i b => store b (g i) (f i))

def forwardMap (P : Plan) (Q R : Mem ℕ) (u : ℕ) :=
  patch Q (item P R u) P.slot (P.length+1)
def inverseMap (P : Plan) (R : Mem ℕ) (u : ℕ) :=
  patch R P.slot (item P R u) (P.length+1)

theorem patch_other (Q : Mem ℕ) (g f : ℕ → ℕ) (e : ∀ j < k, b ≠ g j) :
    patch Q g f k b = Q b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [patch,scan,store_other _ _ (e k (by omega))]
    exact ih fun j l => e j (by omega)

theorem patch_here (Q : Mem ℕ) {g : ℕ → ℕ} (f : ℕ → ℕ)
    (e : Set.InjOn g (range k)) (m : j < k) :
    patch Q g f k (g j) = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [patch,scan]
    rcases (Nat.le_of_lt_succ m).eq_or_lt with rfl|l
    · rw [store_same]
    have q : g j ≠ g k := fun h => l.ne (e (mem_range.mpr m) (mem_range.mpr (by omega)) h)
    rw [store_other _ _ q]
    exact ih (e.mono (range_mono (Nat.le_succ _))) l

end

end

/-! All writes have distinct source handles and distinct destination positions, including the new entry. -/
section
variable {S T U V : Finset ℕ} {a b c f g h i j k m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {Q R : Mem ℕ} {f₀ g₀ : X → Mem ℕ}
variable {D : Finset ℕ} (d : P.Valid H S a h) (e : Links D S Q R) (l : u ∉ D)

section

theorem item_at (R : Mem ℕ) (m : j < P.length) : item P R u j = R (P.origin j) :=
  ite_eq_right m.ne

theorem item_end (P : Plan) (R : Mem ℕ) (u : ℕ) : item P R u P.length = u :=
  ite_eq_left rfl

include d e l
theorem item_inj : Set.InjOn (item P R u) (range (P.length+1)) := by
  have y (i : ℕ) (m : i < P.length) : P.origin i ∈ S := (mem_block.mp (d.old_mem m)).1
  have z (i j : ℕ) (r : i < j) (q : j ≤ P.length) : item P R u i ≠ item P R u j := by
    have t := r.trans_le q
    rw [item_at _ t]
    rcases q.eq_or_lt with q|q
    · subst j
      rw [item_end]
      exact fun p => l (p ▸ (e.reverse _ (y i t)).1)
    rw [item_at _ q]
    exact fun b => (d.old_strict r q).ne (e.rinj (y i t) (y j q) b)
  intro i m j b v
  rcases lt_trichotomy i j with t|t|t
  · exact (z _ _ t (Nat.le_of_lt_succ (mem_range.mp b)) v).elim
  · exact t
  exact (z _ _ t (Nat.le_of_lt_succ (mem_range.mp m)) v.symm).elim

theorem patch_pair (m : j ≤ P.length) :
    forwardMap P Q R u (item P R u j) = P.slot j ∧
    inverseMap P R u (P.slot j) = item P R u j :=
  ⟨patch_here _ _ (item_inj d e l) (Nat.lt_succ_of_le m),
    patch_here _ _ d.slot_inj (Nat.lt_succ_of_le m)⟩

end

/-! The two maps remain mutual inverses, and every old handle resolves to the relocation of its original address. -/
section

include d e l

theorem pair_at (m : b ∈ S) :
    forwardMap P Q R u (R b) = move S a h b ∧
    inverseMap P R u (move S a h b) = R b := by
  by_cases t : idx b h = idx a h
  · obtain ⟨j,r,rfl⟩ := d.in_strip (mem_block.mpr ⟨m,t⟩)
    have q := patch_pair d e l r.le
    rwa [item_at _ r,d.new r] at q
  rw [move,ite_eq_right t]
  constructor
  · rw [forwardMap,patch_other _ _ _ ?_]
    · exact (e.reverse b m).2
    intro j r
    rcases (Nat.le_of_lt_succ r).eq_or_lt with rfl|s
    · rw [item_end]
      exact fun y => l (y ▸ (e.reverse b m).1)
    rw [item_at _ s]
    obtain ⟨w,v⟩ := mem_block.mp (d.old_mem s)
    exact fun y => t ((congrArg (fun z => idx z h) (e.rinj m w y)).trans v)
  rw [inverseMap,patch_other _ _ _ ?_]
  intro j r y
  exact t ((congrArg (fun z => idx z h) y).trans (d.slot_idx (Nat.le_of_lt_succ r)))

theorem patch_old (m : x ∈ D) : forwardMap P Q R u x = move S a h (Q x) := by
  have z := (pair_at d e l (e.forward x m).1).1
  rwa [(e.forward x m).2] at z

theorem pair_end :
    forwardMap P Q R u u = fresh S a h ∧
    inverseMap P R u (fresh S a h) = u := by
  have z := patch_pair d e l le_rfl
  rwa [item_end,d.extra] at z

theorem patch_links :
    Links (insert u D) (refile S a h) (forwardMap P Q R u) (inverseMap P R u) := by
  obtain ⟨q,z⟩ := pair_end d e l
  constructor
  · intro x m
    rcases mem_insert.mp m with rfl|t
    · rw [q];exact ⟨fresh_mem ..,z⟩
    rw [patch_old d e l t]
    obtain ⟨v,w⟩ := e.forward x t
    exact ⟨move_mem v ..,((pair_at d e l v).2.trans w)⟩
  intro p y
  rw [refile_eq d.room] at y
  rcases mem_insert.mp y with rfl|t
  · rw [z];exact ⟨mem_insert_self ..,q⟩
  obtain ⟨b,m,rfl⟩ := mem_image.mp t
  obtain ⟨m₁,m₂⟩ := pair_at d e l m
  rw [m₂]
  exact ⟨mem_insert_of_mem (e.reverse b m).1,m₁⟩

end

end

/-! Both lookup directions are populated by explicit single-cell writes. -/
section
variable {S T U V : Finset ℕ} {a b c e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}

theorem line_item (p : Fixed F p₀) (b : Fixed F f₁) (a : Fixed F a₀)
    (j : Fixed F j₀) (x : I → X) :
    Paid F x (fun i => item (p₀ (x i)) (f₁ (x i)) (a₀ (x i)) (j₀ (x i)))
      (fun i => (line (p₀ (x i)):ℝ)) := by
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  exact (Paid.input.pair (line_origin p j x)).thenFixed
    (Fixed.by_test ((u.fst.seq j).eq (fixed_length (u.fst.seq p)))
      (u.fst.seq a) ((u.fst.seq b).get u.snd)) (line_budget _)

theorem paid_forward (p : Fixed F p₀) (b : Fixed F f₁) (a : Fixed F a₀)
    {f : X → Mem ℕ} (c : Fixed F f) (x : I → X) :
    Paid F x (fun i => forwardMap (p₀ (x i)) (f (x i)) (f₁ (x i)) (a₀ (x i)))
      (fun i => (bill (p₀ (x i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Mem ℕ)
  have t := v.fst.fst
  have u := t.seq p
  refine pay_lines (p₀:=p₀) (f:=f)
    (fun x j M => store M (item (p₀ x) (f₁ x) (a₀ x) j) ((p₀ x).slot j))
    ((fixed_length p).inc (.num 1)) x (fun _ => le_rfl) (c.paid x (bill_budget _)) ?_
  have y := Fixed.var (F:=F) (X:=((X × ℕ) × Mem ℕ) × ℕ)
  exact (Paid.input.pair (line_item u (t.seq b) (t.seq a) v.fst.snd id)).thenFixed
    (y.fst.snd.put y.snd (y.fst.seq (fixed_slot u v.fst.snd))) (line_budget _)

theorem paid_inverse (p : Fixed F p₀) (b : Fixed F f₁) (a : Fixed F a₀) (x : I → X) :
    Paid F x (fun i => inverseMap (p₀ (x i)) (f₁ (x i)) (a₀ (x i)))
      (fun i => (bill (p₀ (x i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Mem ℕ)
  have t := v.fst.fst
  have u := t.seq p
  refine pay_lines (p₀:=p₀) (f:=f₁)
    (fun x j M => store M ((p₀ x).slot j) (item (p₀ x) (f₁ x) (a₀ x) j))
    ((fixed_length p).inc (.num 1)) x (fun _ => le_rfl) (b.paid x (bill_budget _)) ?_
  have y := Fixed.var (F:=F) (X:=((X × ℕ) × Mem ℕ) × ℕ)
  exact (Paid.input.pair (line_item u (t.seq b) (t.seq a) v.fst.snd id)).thenFixed
    (y.fst.snd.put (y.fst.seq (fixed_slot u v.fst.snd)) y.snd) (line_budget _)

end

/-! An ordered file with stable integer handles, an occupied-slot index and two inverse tables. -/
section
variable {S T U V : Finset ℕ} {a b c f g h i j k m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}
variable {D E W : Finset ℕ}

abbrev File := Board × Mem ℕ × Mem ℕ
def blankFile : File := (clear,fun _ => 0,fun _ => 0)

structure Stored (H : ℕ) (D S : Finset ℕ) (c : File) : Prop where
  balanced : Fit H S
  occupied : Registers H S c.1
  links : Links D S c.2.1 c.2.2

def record (P : Plan) (c : File) (u : ℕ) : File :=
  (transport P c.1 true,forwardMap P c.2.1 c.2.2 u,inverseMap P c.2.2 u)

def Keeps (H : ℕ) (c : File) (E : Finset ℕ) (M : Board) :=
  Registers H (E.image c.2.1) M

theorem Registers.empty (H : ℕ) : Registers H ∅ clear := by
  have e : signs ∅ = (fun _ => 0) := by funext i;simp [signs]
  rw [Registers,e]
  exact PriorityTree.fresh _

theorem Stored.start (H : ℕ) : Stored H ∅ ∅ blankFile :=
  ⟨Fit.empty _,Registers.empty _,⟨by simp,by simp⟩⟩

theorem Keeps.empty (c : File) (H : ℕ) : Keeps H c ∅ clear := by
  rw [Keeps,image_empty];exact Registers.empty _

variable {C₀ : File} (s₀ : Stored H D S C₀)
include s₀

theorem Stored.small (v : i ∈ D) : C₀.2.1 i < 2^H :=
  s₀.balanced.width _ (s₀.links.forward i v).1

theorem Stored.schedule (r : #D < limit H) (q : a < 2^H) :
    (plan C₀.1 H a).Valid H S a (ladder C₀.1 a H).1.1 :=
  s₀.occupied.counts.plan (s₀.links.card ▸ r) q

theorem Stored.next (p : P.Valid H S a h) (l : u ∉ D) :
    Stored H (insert u D) (refile S a h) (record P C₀ u) := by
  have q := p.full s₀.occupied
  have v := patch_links p s₀.links l
  obtain ⟨_,_,w,t,_⟩ := p
  exact ⟨s₀.balanced.preserved w t,q,v⟩

end

end NR53.OrderTree
