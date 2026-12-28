import GMP.Time.Search.PressGrow

/-!
# Composing many local event jobs
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

def Booked (K : ℕ) (Q : ℕ → Card) (d g i j : ℕ) :=
  g < K ∧ (Q g).stage.issued i j ∧ (Q g).b.date i j = d

def Edge (K : ℕ) (Q : ℕ → Card) (d x y : ℕ) :=
  ∃ g < K, ∃ i j, (Q g).b.edges i j ∧ (Q g).b.index i = x ∧
    (Q g).b.index j = y ∧ (Q g).b.date i j = d

def Keep (K : ℕ) (Q R : ℕ → Card) :=
  ∀ g < K, Cert.Kept (Q g).b (R g).b

def none : Mini.Rel := fun _ _ => False

structure Span (K d : ℕ) (Q R : ℕ → Card) (Y : Mini.Rel) (M N : Mail) : Prop where
  keep : Keep K Q R
  preserve : ∀ ⦃d g i j⦄, Due M d g i j → Due N d g i j
  prior : ∀ ⦃d g i j⦄, Booked K Q d g i j → Booked K R d g i j
  booked : ∀ ⦃d g i j⦄, Booked K R d g i j → Booked K Q d g i j ∨ Due N d g i j
  sound : ∀ ⦃d g i j⦄, Due N d g i j → Due M d g i j ∨ Booked K R d g i j
  appears : ∀ e, e ∈ N.2 ↔ e ∈ M.2 ∨ ∃ x y, Y x y ∧ e = sentNow d x y
  legal : ∀ ⦃x y⦄, Y x y → Edge K R d x y

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}

theorem Keep.trans (a : Keep K Q R) (b : Keep K R S) : Keep K Q S := by
  intro g h
  have w := a _ h
  have t := b _ h
  exact ⟨w.edges.trans t.edges,fun p => (w.date p).trans (t.date (w.edges _ _ p)),
    fun p => (w.high p).trans (t.high (w.edges _ _ p)),
    fun p => (w.low p).trans (t.low (w.edges _ _ p))⟩

theorem Keep.edge (a : Keep K Q R) (e : Edge K Q d x y) : Edge K R d x y := by
  obtain ⟨g,h,i,j,t,u,v,l⟩ := e
  have m := a _ h
  exact ⟨g,h,i,j,m.edges _ _ t,(m.high t).symm.trans u,
    (m.low t).symm.trans v,(m.date t).symm.trans l⟩

theorem Span.refl (K d : ℕ) (Q : ℕ → Card) (M : Mail) : Span K d Q Q none M M :=
  ⟨fun _ _ => .same _,fun _ _ _ _ t => t,fun _ _ _ _ t => t,
    fun _ _ _ _ t => .inl t,fun _ _ _ _ t => .inl t,by simp [none],fun _ _ t => t.elim⟩

theorem Span.trans (a : Span K d Q R Y M M') (b : Span K d R S T M' N) :
    Span K d Q S (combine Y T) M N := by
  refine ⟨a.keep.trans b.keep,fun _ _ _ _ t => b.preserve (a.preserve t),
    fun _ _ _ _ t => b.prior (a.prior t),?_,?_,?_,?_⟩
  · intro f g i j p
    rcases b.booked p with q|q
    · exact (a.booked q).imp_right (fun t => b.preserve t)
    exact .inr q
  · intro f g i j p
    rcases b.sound p with q|q
    · exact (a.sound q).imp_right (fun t => b.prior t)
    exact .inr q
  · intro e
    rw [b.appears,a.appears,or_assoc]
    exact or_congr Iff.rfl (by simp [combine,or_and_right,exists_or])
  intro x y e
  exact e.elim (fun t => b.keep.edge (a.legal t)) (fun t => b.legal t)

theorem Span.follow (a : Span K d Q R Y M M') (b : Span K d R S none M' N) :
    Span K d Q S Y M N := by
  have m : combine Y none = Y := by funext i j; simp [combine,none]
  rw [← m]
  exact a.trans b

end GMP.Search.Hall

/-!
# Preservation at all older positions
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}

theorem Keep.update (u : Cert.Kept (Q g).b q.b) : Keep K Q (Function.update Q g q) := by
  intro i _
  by_cases h : i = g
  · subst i
    rw [Function.update_self]
    exact u
  rw [Function.update_of_ne h]
  exact .same _

theorem issued (h : Folio.Good p k K v Q w) (u : g < K) :
    Included (Q g).stage.issued (Q g).b.edges := by
  obtain ⟨_,_,t⟩ := h.held u
  exact Cert.issued_edges t.stored.funds

theorem atRow (h : Folio.Good p k K v Q w) (u : g < K) (y : Cert.Kept (Q g).b q.b)
    (b : Delivers g (Cert.Clock q.b d) (Q g).stage.issued q.stage.issued Y M N) :
    Span K d Q (Function.update Q g q) Y M N := by
  have date : ∀ i j, (Q g).stage.issued i j → (Q g).b.date i j = q.b.date i j :=
    fun i j e => y.date (issued h u i j e)
  refine ⟨Keep.update y,fun _ _ _ _ z => b.preserve _ z,?_,?_,?_,b.appears,?_⟩
  · rintro a i j k ⟨v,r,t⟩
    unfold Booked
    by_cases l : i = g
    · subst i
      rw [Function.update_self]
      exact ⟨u,b.prior _ _ r,(date _ _ r).symm.trans t⟩
    rw [Function.update_of_ne l]
    exact ⟨v,r,t⟩
  · intro a i j k t
    unfold Booked at t
    by_cases l : i = g
    · subst i
      rw [Function.update_self] at t
      obtain ⟨_,r,rfl⟩ := t
      exact (b.booked _ _ r).imp_left (fun z => ⟨u,z,date _ _ z⟩)
    rw [Function.update_of_ne l] at t
    exact .inl t
  · intro a i j k t
    rcases b.sound t with t|⟨rfl,z,l⟩
    · exact .inl t
    unfold Booked
    rw [Function.update_self]
    exact .inr ⟨u,z,l⟩
  intro x z l
  obtain ⟨i,j,w,f,v,t⟩ := b.legal l
  exact ⟨g,u,i,j,by rw [Function.update_self]; exact ⟨w,f,v,t⟩⟩

theorem turn_kept (q : Card) (u : Bool) (i : ℕ) : Cert.Kept q.b (alter q.b u i) := by
  cases u
  · exact ⟨fun _ _ p => ⟨p.1,.inl p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨fun _ _ p => ⟨.inl p.1,p.2⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem file_kept (h : Held p q s) (a : ℕ) (m : Sample) (mode : Mode) :
    Cert.Kept q.b (q.file a m mode).b := by
  have z := more_kept h a m
  cases mode with
  | off | target => exact z
  | lamp u =>
    have y := turn_kept (q.more a m) u q.b.n
    exact ⟨z.edges.trans y.edges,fun p => (z.date p).trans (y.date (z.edges _ _ p)),
      fun p => (z.high p).trans (y.high (z.edges _ _ p)),
      fun p => (z.low p).trans (y.low (z.edges _ _ p))⟩

end GMP.Search.Hall

/-!
# The five scalar updates of the sparse row store
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}

theorem retime {R : Mini.Rel} (h : Delivers g b R I none M N) (d : ℕ) :
    Delivers g (Cert.Clock b d) R I none M N :=
  ⟨h.preserve,h.prior,h.booked,h.sound,fun e => by simp [h.appears,none],
    fun _ _ t => t.elim⟩

abbrev Book (X : Type) := Folio.File X × Mail
abbrev Pack (X : Type) := Book X × IDs
abbrev Tag := Bool × ℕ × ℕ
abbrev Head := Bool × ℕ

def day (p : Library X) (z : Book X × ℕ × Head) :=
  Folio.run p (dayJob p) (z.1.1,z.2.1,z.2.2,z.2.1,z.1.2)

def turn (p : Library X) (z : Book X × ℕ × Tag) :=
  Folio.run p (turnJob p) (z.1.1,z.2.1,z.2.2,z.2.1,z.1.2)

def activate (p : Library X) (z : Pack X × ℕ × Head) :=
  Cost.bind (Folio.run p (growJob p) (z.1.1.1,z.2.1,z.2.2,z.2.1,z.1.1.2,z.1.2)) fun u =>
  ret ((u.1,u.2.1),u.2.2)

def register (p : Library X) (z : Book X × ℕ × Docket.Label) :=
  Cost.bind (Folio.run p (enterJob p) (z.1.1,z.2.1,z.2.2,z.2.1,z.1.2)) fun u =>
  ret ((u.1,u.2.2),u.2.1)

def tag (p : Library X) (z : Folio.File X × ℕ × Tag) :=
  Cost.bind (Folio.run p (tagJob p) z) fun u => ret u.1

theorem day_checked (p : Library X) : Checked Bit (day p) := by
  unfold day; certify_cost [Folio.run_checked p (dayJob p)]

theorem turn_checked (p : Library X) : Checked Bit (turn p) := by
  unfold turn; certify_cost [Folio.run_checked p (turnJob p)]

theorem activate_checked (p : Library X) : Checked Bit (activate p) := by
  unfold activate; certify_cost [Folio.run_checked p (growJob p)]

theorem register_checked (p : Library X) : Checked Bit (register p) := by
  unfold register; certify_cost [Folio.run_checked p (enterJob p)]

theorem tag_checked (p : Library X) : Checked Bit (tag p) := by
  unfold tag; certify_cost [Folio.run_checked p (tagJob p)]

noncomputable def bill (K r : ℕ) (Q : ℕ → Card) (M : Mail) :=
  Folio.reserve K (17+r) Q + r*Press.length M

theorem bill_one (u : g < K) (Q : ℕ → Card) (q : Card) (M N : Mail) (r : ℕ) :
    bill K r (Function.update Q g q) N + debt (Q g) M r =
    bill K r Q M + debt q N r := by
  have h := Folio.reserve_eq u q Q (17+r)
  unfold bill debt
  omega

end GMP.Search.Hall

/-!
# Physical prepass, including the marking pass
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
attribute [local irreducible] Folio.run 

theorem tag_spec (h : Folio.Good p k K v Q w) (u : g < K)
    (e : i < (Q g).b.k) (f : j < (Q g).b.k) :
    ∃ w' n, tag p (w,g,(Q g).b.up,i,j) = (w',n) ∧ n ≤ Folio.charge p + 22 ∧
      Folio.Good p k K v (Function.update Q g ((Q g).note i j)) w' ∧ w'.1 = w.1 := by
  let P (q : Card) (_ : Bool) (n : ℕ) := q = (Q g).note i j ∧ n = 21
  have y := Folio.run_spec h u (tagJob p) ((Q g).b.up,i,j) (P:=P)
  have w₀ : ∀ z, Held p (Q g) z → ∃ q z' y n,
      (tagJob p).run (z,(Q g).b.up,i,j) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n := by
    intro z c
    obtain ⟨z',w,m,t⟩ := stamp_spec c e f
    exact ⟨_,_,_,_,w,m,t,rfl,rfl⟩
  obtain ⟨w',q,y,n,b,d,o,k,t,rfl,rfl⟩ := y w₀
  refine ⟨w',21+b+0+1,?_,by omega,k,t⟩
  simp only [tag,Cost.bind,d,ret]

theorem day_spec (h : Folio.Good p k K v Q w) (u : g < K)
    (e : Timed ((Q g).atTime f) d x J) (s : d < f) (r : ℕ) (M : Mail) :
    ∃ w' N q Y n, day p ((w,M),g,(Q g).b.up,f) = ((w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v (Function.update Q g q) w' ∧
      (∃ t, q = (Q g).record t) ∧ Stable q f 0 (combine J Y) ∧
      Span K f Q (Function.update Q g q) Y M N ∧
      n+bill K r (Function.update Q g q) N ≤ Folio.charge p+285+bill K r Q M := by
  let P (q : Card) (N : Mail) (n : ℕ) := ∃ t Y, q = (Q g).record t ∧
    Stable q f 0 (combine J Y) ∧ Delivers g (Cert.Clock q.b f) (Q g).stage.issued
      q.stage.issued Y M N ∧ n+debt q N r ≤ 285+debt (Q g) M r
  let a := (((Q g).b.up,f),g,M)
  have y := Folio.run_spec h u (dayJob p) a (P:=P)
  have one : ∀ z, Held p (Q g) z → ∃ q z' y n,
      (dayJob p).run (z,a) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n := by
    intro z w
    obtain ⟨z',N,t,Y,n,d,c,g',v,w',l⟩ := day_pass (w.atTime f) e s g r M
    exact ⟨(Q g).record t,z',N,n,d,c,g'.atTime (Q g).b.day,t,Y,rfl,
      v.atTime (Q g).b.day,w',l⟩
  obtain ⟨w',q,N,n,j,d,c,z,m,t,Y,w₀,v₀,e₀,l⟩ := y one
  have k₀ : Cert.Kept (Q g).b q.b := by rw [w₀]; exact .same _
  have b := bill_one u Q q M N r
  exact ⟨w',N,q,Y,_,d,m,z,⟨t,w₀⟩,v₀,atRow h u k₀ e₀,by omega⟩

end GMP.Search.Hall

/-!
# The two activation routines on an addressed record
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
attribute [local irreducible] Folio.run 

theorem turn_spec (h : Folio.Good p k K v Q w) (u : g < K)
    (e : Stable (Q g) d x J) (s : NewHigh ((Q g).atTime d) i x) (r : ℕ) (M : Mail) :
    ∃ w' N q Y n, turn p ((w,M),g,(Q g).b.up,d,i) = ((w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v (Function.update Q g q) w' ∧
      (∃ t C, q = ((Q g).openAt true i).replace t C) ∧
      Stable q d ((Q g).b.index i) (combine J Y) ∧
      Span K d Q (Function.update Q g q) Y M N ∧
      (∀ x y, Y x y → (Q g).b.index i = x) ∧
      n+bill K r (Function.update Q g q) N ≤ Folio.charge p+571+bill K r Q M := by
  let P (q : Card) (N : Mail) (n : ℕ) :=
    (∃ t C, q = ((Q g).openAt true i).replace t C) ∧ ∃ Y,
      Stable q d ((Q g).b.index i) (combine J Y) ∧
      Delivers g (Cert.Clock q.b d) (Q g).stage.issued q.stage.issued Y M N ∧
      (∀ x y, Y x y → (Q g).b.index i = x) ∧ n+debt q N r ≤ 571+debt (Q g) M r
  let a := (((Q g).b.up,d,i),g,M)
  have y := Folio.run_spec h u (turnJob p) a (P:=P)
  have one : ∀ z, Held p (Q g) z → ∃ q z' y n,
      (turnJob p).run (z,a) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n := by
    intro z w
    obtain ⟨z',N,t,C,Y,n,d,c,g',v,w',a,l⟩ := high_pass (w.atTime d) (e.atTime d) s g r M
    exact ⟨((Q g).openAt true i).replace t C,z',N,n,d,c,g'.atTime (Q g).b.day,
      ⟨t,C,rfl⟩,Y,v.atTime (Q g).b.day,w',a,l⟩
  obtain ⟨w',q,N,n,j,d₀,c,z,m,w₀,Y,v₀,e₀,a₀,l⟩ := y one
  have k₀ : Cert.Kept (Q g).b q.b := by
    obtain ⟨t,C,rfl⟩ := w₀
    exact turn_kept (Q g) true i
  have b := bill_one u Q q M N r
  exact ⟨w',N,q,Y,_,d₀,m,z,w₀,v₀,atRow h u k₀ e₀,a₀,by omega⟩

theorem activate_spec (h : Folio.Good p k K v Q w) (u : g < K)
    (e : Stable (Q g) d x J) (s : FreshLamp (Q g) d false i) (r : ℕ) (M : Mail) (U : IDs) :
    ∃ w' N V q n, activate p (((w,M),U),g,(Q g).b.up,i) = (((w',N),V),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v (Function.update Q g q) w' ∧
      (∃ t P, q = (((Q g).openAt false i).record t).track P ∧ Reached (Q g) i U V P) ∧
      Stable q d x J ∧ Span K d Q (Function.update Q g q) none M N ∧
      n+bill K r (Function.update Q g q) N + r*V.size ≤
        Folio.charge p+400+bill K r Q M+r*U.size := by
  let P (q : Card) (z : Mail × IDs) (n : ℕ) :=
    (∃ t A, q = (((Q g).openAt false i).record t).track A ∧ Reached (Q g) i U z.2 A) ∧
      Stable q d x J ∧ Delivers g q.b (Q g).stage.issued q.stage.issued none M z.1 ∧
      n+debt q z.1 r+r*z.2.size ≤ 399+debt (Q g) M r+r*U.size
  let a := (((Q g).b.up,i),g,M,U)
  have y := Folio.run_spec h u (growJob p) a (P:=P)
  have one : ∀ z, Held p (Q g) z → ∃ q z' y n,
      (growJob p).run (z,a) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n := by
    intro z w
    obtain ⟨z',N,V,t,A,n,w',c,g',v,e₀,a,l⟩ := low_pass w e s g r M U
    exact ⟨_,z',_,n,w',c,g',⟨t,A,rfl,a⟩,v,e₀,l⟩
  obtain ⟨w',q,⟨N,V⟩,n,j,d₀,c,z,m,w₀,v₀,e₀,l⟩ := y one
  have k₀ : Cert.Kept (Q g).b q.b := by
    obtain ⟨t,A,rfl,_⟩ := w₀
    exact turn_kept (Q g) false i
  have b := bill_one u Q q M N r
  refine ⟨w',N,V,q,n+j+0+1,?_,m,z,w₀,v₀,atRow h u k₀ (retime e₀ d),?_⟩
  · simp only [activate,Cost.bind,d₀,ret,a] at d₀ ⊢
  change n+debt q N r+r*V.size ≤ _ at l
  omega

end GMP.Search.Hall

/-!
# The cost of adding one slot, live or dormant
-/

namespace GMP.Search.Hall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
attribute [local irreducible] Folio.run 

variable {m : Sample} {mode : Mode}

def entryPrice (p : Library X) (k n r : ℕ) := Folio.charge p + insertion p k n r + 1

theorem register_spec (a₀ : Folio.Good p k K v Q w) (u : g < K)
    (e : Stable (Q g) d x J) (a : ℕ) (m : Sample) (r : ℕ)
    (depth : (Q g).b.k ≤ 2^h) (space : (Q g).b.n+1 < (Q g).b.k)
    (ok : Allowed (Q g).b.k m) (s : mode.ok ((Q g).more a m) d (Q g).b.n) (M : Mail) :
    ∃ w' N q n, register p ((w,M),g,Docket.label (Q g).b.up h a m mode) =
        (((w',N),(Q g).b.n),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v (Function.update Q g q) w' ∧
      (∃ t, q = ((Q g).file a m mode).record t) ∧
      Stable q d x J ∧ Span K d Q (Function.update Q g q) none M N ∧
      n+bill K r (Function.update Q g q) N ≤ entryPrice p (Q g).b.k h r + bill K r Q M := by
  let P (q : Card) (z : ℕ × Mail) (n : ℕ) :=
    z.1 = (Q g).b.n ∧ (∃ t, q = ((Q g).file a m mode).record t) ∧
    Stable q d x J ∧ Delivers g q.b (Q g).stage.issued q.stage.issued none M z.2 ∧
    n+debt q z.2 r ≤ insertion p (Q g).b.k h r + debt (Q g) M r
  let c := (Docket.label (Q g).b.up h a m mode,g,M)
  have y := Folio.run_spec a₀ u (enterJob p) c (P:=P)
  have one : ∀ z, Held p (Q g) z → ∃ q z' y n,
      (enterJob p).run (z,c) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n := by
    intro z w
    obtain ⟨z',N,t,n,d,l,g',v,b,w'⟩ := register_pass w e g a r m depth space ok s M
    exact ⟨_,z',_,n,d,l,g',rfl,⟨t,rfl⟩,v,b,w'⟩
  obtain ⟨w',q,⟨i,N⟩,n,j,d₀,c₀,z,m₀,rfl,w₀,v₀,e₀,l⟩ := y one
  have k₀ : Cert.Kept (Q g).b q.b := by
    obtain ⟨t,rfl⟩ := w₀
    obtain ⟨_,_,a'⟩ := a₀.held u
    exact file_kept a' a m mode
  have b := bill_one u Q q M N r
  refine ⟨w',N,q,n+j+0+1,?_,m₀,z,w₀,v₀,atRow a₀ u k₀ (retime e₀ d),?_⟩
  · simp only [register,Cost.bind,d₀,ret,c] at d₀ ⊢
  change n+debt q N r ≤ _ at l
  unfold entryPrice
  omega

end GMP.Search.Hall

