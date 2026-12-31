import Rank2.Internal.Stride

/-! Random access to the schedule, including all protected tests
and the parent chosen at each expansion step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Plan
open Cut

abbrev Sites (m : ℕ) := Table Tag (AddrV m)
abbrev Logs (m : ℕ) := Table Key (Ride.Log m)
abbrev TicketW (m : ℕ) := Both (Both (Sites m) (Sites m)) (Logs m)
abbrev ParentsW (m : ℕ) := Table Bool (Track m)
abbrev WireP (m : ℕ) := Both (Mask m) (Both (TicketW m) (ParentsW m))

variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {X : A K} {W Z : Cells m K} {R : Reader A m}
    {i j t p q k l : Fin m} {u : Bool} {S V : Set (Fin m)} {T : Ticket m}
    {f : Parents m} {P : Code A (WireP m)} {counts : Count}

def ticket (T : Ticket m) : TicketW m K :=
  ((T.sites,mate T.sites),fun e => (T.a e,T.b e))

def pack (k : Fin m) (T : Ticket m) (f : Parents m) : WireP m K :=
  (included (leaves k),ticket T,f)

omit [DecidableEq K] in
theorem ticket_low (g : Gauge K) (T : Ticket m) : Low g 0 (TicketW m) (ticket T) :=
  ⟨⟨fun _ => trivial,fun _ => trivial⟩,fun _ => ⟨fun _ => trivial,fun _ => trivial⟩⟩

omit [DecidableEq K] in
theorem low (g : Gauge K) (k : Fin m) (T : Ticket m) (f : Parents m) :
    Low g 0 (WireP m) (pack k T f) :=
  ⟨low_mask g (leaves k),ticket_low g T,fun u => low_track g (f u)⟩

def name (P : Code A (WireP m)) (i : Tag) : SiteAddr A m :=
  ((((P.seq .snd).seq .fst).seq .fst).seq .fst).atIdx i

def buddy (P : Code A (WireP m)) (i : Tag) : SiteAddr A m :=
  ((((P.seq .snd).seq .fst).seq .fst).seq .snd).atIdx i

def parent (P : Code A (WireP m)) (d : Key) : Code A (Track m) :=
  ((((P.seq .snd).seq .fst).seq .snd).atIdx d).seq .fst

def child (P : Code A (WireP m)) (d : Key) : Code A (Track m) :=
  ((((P.seq .snd).seq .fst).seq .snd).atIdx d).seq .snd

def prev (P : Code A (WireP m)) (u : Bool) : Code A (Track m) :=
  ((P.seq .snd).seq .snd).atIdx u

def choose (P : Code A (WireP m)) (R : Reader A m) (u : Bool) (l : Fin m) :=
  Stride.choose R u (name P (index u)) (buddy P (index u)) (child P (index u,true)) (prev P u) l

variable (hp : Peek g P X (pack k T f))
include hp

theorem name_ok (a : Tag) : Cost g (name P a) X (T.sites a) 2 0 :=
  (hp.right.left.left.left.cost (h := 0) (fun _ => trivial)).get a

theorem buddy_ok (a : Tag) : Cost g (buddy P a) X (mate T.sites a) 2 0 :=
  (hp.right.left.left.right.cost (h := 0) (fun _ => trivial)).get a

theorem parent_ok (a : Key) : Cost g (parent P a) X (T.a a) 2 0 := by
  have he := (hp.right.left.right.cost (ticket_low g T).2).get a
  exact (he.seq (Cost.fst (D := Track m) (B := Track m)
    (low_track g (T.a a)) (T.b a))).weaken le_rfl le_rfl

theorem child_ok (a : Key) : Cost g (child P a) X (T.b a) 2 0 := by
  have he := (hp.right.left.right.cost (ticket_low g T).2).get a
  exact (he.seq (Cost.snd (A := Track m) (B := Track m)
    (T.a a) (low_track g (T.b a)))).weaken le_rfl le_rfl

theorem prev_ok (a : Bool) : Cost g (prev P a) X (f a) 2 0 :=
  (hp.right.right.cost (h := 0) (fun _ _ => trivial)).get a

theorem at_name (a : Tag) : At g (name P a) X (T.sites a) :=
  (name_ok hp a).weaken (by decide) le_rfl

theorem at_child (a : Key) (l : Fin m) : At g ((child P a).atIdx l) X (T.b a l) :=
  ((child_ok hp a).get l).weaken (by decide) le_rfl

theorem choose_ok (hr : Reads g R X Z w h) (hs : Pace W Z (leaves k) T f counts)
    (hl : counts u = l.val) :
    Yields g (choose P R u l) X
      (Stride.claim Z u (terrain (T.root u) (T.other u) (T.path u) l.val) (T.path u l))
      (Stride.time l.val w) (Reads.high h) := by
  have ht := hs.trees u
  rw [hl] at ht
  exact Stride.choose_ok hr (at_name hp _) ((buddy_ok hp _).weaken (by decide) le_rfl)
    ((child_ok hp _).weaken (by decide) le_rfl) ((prev_ok hp _).weaken (by decide) le_rfl)
    ht (hs.valid.tour u)

end Rank2.Internal.Star.Plan
