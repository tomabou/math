import NR15.Flag.MachineProgram
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR53.Phys.Bands NR53.Packing
open NR15.Tier NR15.Run NR15.Tier.Fold
open NR15.Flag.Ordered NR15.Flag.Aux Numerical
open scoped Classical
open Sight Course Vault
variable {F : Type} [Field F] [DecidableEq F]
  {N m t : ℕ} {x : Cabinet F} {s : Fin N → ℤ} {i j : Fin N} {a : Fold.Slot x}
  {M : Fold.Panel F} {y : Publication F N (Fin m)} {d : Ledger F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} (r : Profile M x τ f)
  {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Q : Mix.Reg F N} {ξ : Mem ℕ}

abbrev Shelf := Mem Card × TagTree.Array
def rev (c : Card) : Card := ((c.1.1,c.1.2.1,c.1.2.2.1,c.1.1.2),c.2)
def take (M : Fold.Panel F) (W : Shelf) (b : Bool) (i : ℕ) : Card :=
  if firstAt (Fold.Panel.directory M).1 i = 0 then
    if b then rev (W.1 i) else W.1 i
  else dummy
def stock (M : Fold.Panel F) (W : Shelf) (b : Bool) :=
  tab dummy (Fold.Panel.directory M).1.1 (take M W b)
def state (M : Fold.Panel F) (W : Shelf) (b : Bool) : Course.State F :=
  (0,((stock M W b,W.2),fun _ => blank F),fun _ => (0,archive F 0))
def led (M : Fold.Panel F) (W : Shelf) (b : Bool) : Vault.Shelf F :=
  (M,state M W b)
def address (M : Fold.Panel F) (W : Shelf) (ξ : Mem ℕ) (i : ℕ) : ℕ :=
  let e := Vault.index (led M W true) i
  if e.1 = 0 then ξ i else e.2.2

structure Library (p : Level.Sound N x) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (M : Fold.Panel F) (W : Shelf) (E : (Fin N → F) →ₗ[F] (Fin N → F))
    (Q : Mix.Reg F N) (ξ : Mem ℕ) : Prop where
  leaves : Identifies M W.2 m
  all : ∀ a : Fold.Slot x, top a = 0 → ∃ d : Ledger F N (Fin m), ∃ θ n X,
    Manifest x y s (top a) (hub p a) d (W.1 a.val) W.2 n (limit p a) θ ∧
    Under x (top a) (hub p a) s d X ∧
    ∀ (j : Fin d.n) c, c = false ∨ d.tint j = 1 →
      Q c (Bundle.name (W.1 a.val).1 j.val) (E (X j))
  rows : ∀ (i j : Fin N), j ∈ Level.cell x 0 i → ∃ X,
    Local x s 0 (Level.cell x 0 i) j X ∧
      ∀ c, c = false ∨ s j = 1 → Q c (ξ j.val) (E X)

variable {W : Shelf} (z : Library r.sound y s M W E Q ξ)
    {b : Bool} {θ : d.Slot → Fin N}
    {n : ℕ} (h : Manifest x y s (top a) (hub r.sound a) d (W.1 a.val)
      W.2 n (limit r.sound a) θ) (first : top a = 0)
include r

theorem top_card (a : Fold.Slot x) :
    firstAt (Vault.dir (led M W b)) a.val = top a :=
  Vault.top_at (z:=state M W b) r a
theorem cap_card : Vault.cap (led M W b) = (Level.directory x).1 :=
  Vault.length (z:=state M W b) r

theorem at_card (a : Fold.Slot x) (b : Bool) :
    card (led M W b) a.val = if top a = 0 then
      if b then rev (W.1 a.val) else W.1 a.val
    else dummy := by
  have p : a.val < (Fold.Panel.directory M).1.1 := a.isLt.trans_eq
    (congrArg Prod.fst r.valid.dir).symm
  change tab dummy _ (take M W b) a.val = _
  rw [tab_in _ _ p,take]
  change (if firstAt (Vault.dir (led M W b)) a.val = 0 then _ else _) = _
  rw [top_card r]

include z

theorem put_off (l : top a = 0 → i ∉ Body r.sound a) (Y : Vault.Index) :
    put (led M W b) a.val Y i.val = Y i.val := by
  rw [put,top_card r a]
  split
  next v =>
    obtain ⟨d,θ,n,X,q,_⟩ := z.all a v
    apply scatter_off
    intro k t u
    rw [at_card r,ite_eq_left v] at t u
    cases b <;> (
      change k < Bundle.count (W.1 a.val).1 at t
      change _ = (W.1 a.val).2 k at u
      let j : Fin d.n := ⟨k,t.trans_eq q.stores.len⟩
      have w : i = θ (some j) := Fin.ext (u.trans (q.pos.exact_pos j))
      exact l v (w.symm ▸ in_body.mpr (q.pos.inside (some j))))
  rfl

theorem stay (l : t ≤ (Level.directory x).1)
    (h : ∀ b : Fold.Slot x, t ≤ b.val → top b = 0 → i ∉ Body r.sound b) :
    Vault.index (led M W b) i.val = stream (led M W b) t i.val := by
  rw [Vault.index,cap_card r]
  suffices y : ∀ k, t ≤ k → k ≤ (Level.directory x).1 →
      stream (led M W b) k i.val = stream (led M W b) t i.val from y _ l le_rfl
  intro k g v
  induction g with
  | refl => rfl
  | @step j le ih =>
    exact (put_off (a:=⟨j,v⟩) (b:=b) r z (h _ le) _).trans (ih (Nat.le_of_succ_le v))

theorem blank_index (v : i ∈ Level.cell x 0 j) (h : ¬ Wide x j) :
    Vault.index (led M W b) i.val = (0,0,0) :=
  stay r z (Nat.zero_le _) (fun _ _ _ => unvisited v h _)

theorem at_slot (v : i ∈ Body r.sound a) (h : top a = 0) :
    Vault.index (led M W b) i.val =
      put (led M W b) a.val (stream (led M W b) a.val) i.val := by
  refine stay r z a.isLt ?_
  intro a' g w t
  have f : a = a' := same_slot v t (h.trans_le (Nat.zero_le _)) (w.trans_le (Nat.zero_le _))
  exact (show a.val < a'.val from g).ne (congrArg Fin.val f)

include h first
theorem written (l : Fin d.n) (b : Bool) :
    Vault.index (led M W b) (θ (some l)).val =
      Vault.mark (if b then rev (W.1 a.val) else W.1 a.val) l.val := by
  rw [at_slot r z (in_body.mpr (h.pos.inside _)) first,put,top_card r a,
    ite_eq_left first,at_card r,ite_eq_left first,← h.pos.exact_pos]
  cases b <;> (
    refine scatter_on (l.isLt.trans_eq h.stores.len.symm) ?_
    intro k t u
    let a₁ : Fin d.n := ⟨k,t.trans_eq h.stores.len⟩
    have e : l = a₁ := Option.some.inj (h.pos.inj
      (Fin.ext ((h.pos.exact_pos l).symm.trans (u.trans (h.pos.exact_pos a₁)))))
    exact congrArg (fun j : Fin d.n => Vault.mark _ j.val) e.symm)

theorem recorded (l : Fin d.n) :
    Vault.data (led M W false) (θ (some l)).val =
      (d.n-l.val,d.price l,Bundle.token (W.1 a.val).1 l.val) := by
  have y : boss M (θ (some l)).val = (hub r.sound a).val := by
    rw [axis_name r,← first]
    exact (h.pos.inside _).2
  have w : (θ (some l)).val ≠ (hub r.sound a).val := mt Fin.ext (h.pos.away l)
  rw [Vault.data]
  change note M _ _ = _
  have t : Vault.index (led M W false) (θ (some l)).val = Vault.mark (W.1 a.val) l.val :=
    written r z h first l false
  rw [note,y,ite_eq_right w,t,Vault.mark,h.stores.len,← h.stores.price]
  exact ite_eq_right (Nat.sub_ne_zero_of_lt l.isLt)

theorem addressed (l : Fin d.n) :
    address M W ξ (θ (some l)).val = Bundle.name (W.1 a.val).1 l.val := by
  have t : Vault.index (led M W true) (θ (some l)).val = Vault.mark (rev (W.1 a.val)) l.val :=
    written r z h first l true
  have k : Bundle.count (rev (W.1 a.val)).1 = d.n := h.stores.len
  rw [address,t,Vault.mark,k,ite_eq_right (Nat.sub_ne_zero_of_lt l.isLt)]
  rfl

end NR15.Flag.Ordered.Bottom.Pass.Pier
