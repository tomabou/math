import GMP.Time.Search.HallCard

/-!
# Marking all issued events for one opening date
-/

namespace GMP.Search.Sweep

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall

abbrev Token := ℕ × ℕ × ℕ
abbrev Roll := Array Token

def Listed (K d : ℕ) (Q : ℕ → Card) (l : List Token) :=
  ∀ g i j, (g,i,j) ∈ l ↔ Booked K Q d g i j

def Side (K : ℕ) (v : Bool) (Q : ℕ → Card) :=
  ∀ g < K, (Q g).b.up = v

def Labeled (q : Card) (g : ℕ) (l : List Token) : Card :=
  q.record ⟨q.stage.equiv,q.stage.issued,fun i j => q.stage.due i j ∨ (g,i,j) ∈ l⟩

def marked (Q : ℕ → Card) (l : List Token) : ℕ → Card :=
  fun g => Labeled (Q g) g l

def hit (Q : ℕ → Card) (a : Token) :=
  Function.update Q a.1 ((Q a.1).note a.2.1 a.2.2)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Token} {a₀ : Token}

theorem marked_nil (Q : ℕ → Card) : marked Q [] = Q := by
  funext g
  simp [marked,Labeled,Card.record,Card.replace]

theorem marked_cons (Q : ℕ → Card) (l : List Token) (a : Token) :
    marked Q (a::l) = marked (hit Q a) l := by
  rcases a with ⟨h,i,j⟩
  funext g
  by_cases e : g = h
  · subst g
    have y : (fun x y => (Q h).stage.due x y ∨ (h,x,y) ∈ (h,i,j)::l) =
        (fun x y => stampR (Q h).stage.due i j x y ∨ (h,x,y) ∈ l) := by
      funext x y
      simp [stampR,or_assoc]
    simp only [marked,Labeled,hit,Function.update_self,y,Card.record,Card.note,
      Card.replace,noted]
  simp [marked,Labeled,hit,e]

theorem hit_keep (p : Token) (Q : ℕ → Card) (g : ℕ) :
    (hit Q p g).b = (Q g).b ∧ (hit Q p g).stage.issued = (Q g).stage.issued := by
  by_cases e : g = p.1
  · subst g
    simp [hit,Card.note,Card.replace,noted]
  simp [hit,Function.update_of_ne e]

theorem hit_book (p : Token) (Q : ℕ → Card) (d K g i j : ℕ) :
    Booked K (hit Q p) d g i j ↔ Booked K Q d g i j := by
  rw [Booked,Booked,(hit_keep p Q g).1,(hit_keep p Q g).2]

theorem hit_side (h : Side K v Q) (p : Token) : Side K v (hit Q p) :=
  fun g w => by rw [(hit_keep p Q g).1]; exact h g w

theorem reserve_marked (Q : ℕ → Card) (K r : ℕ) (l : List Token) :
    Folio.reserve K r (marked Q l) = Folio.reserve K r Q := rfl

theorem mark_keep (Q : ℕ → Card) (l : List Token) (K d : ℕ) (M : Mail) :
    Span K d Q (marked Q l) Hall.none M M := by
  have b : ∀ f g i j, Booked K (marked Q l) f g i j ↔ Booked K Q f g i j :=
    fun _ _ _ _ => Iff.rfl
  exact ⟨fun _ _ => .same _,fun _ _ _ _ p => p,
    fun _ _ _ _ t => (b ..).mpr t,fun _ _ _ _ t => .inl ((b ..).mp t),
    fun _ _ _ _ t => .inl t,by simp [Hall.none],fun _ _ t => t.elim⟩

end GMP.Search.Sweep

/-!
# One physical pass to set the due mask of each row
-/

namespace GMP.Search.Sweep

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Token} {a₀ : Token}

def mark (p : Library X) (z : Token × Bool × Folio.File X) :=
  Cost.frame (Hall.tag p) (z.2.1,z.2.2,z.1.1,z.2.1,z.1.2)

def load (p : Library X) := Each.run (mark p) (0,0,0)

theorem scalar : Scalar Bit Token := .pair .index (.pair .index .index)

theorem mark_checked (p : Library X) : Checked Bit (mark p) := by
  unfold mark; certify_cost [Hall.tag_checked p]

theorem load_checked (p : Library X) : Checked Bit (load p) :=
  Each.checked scalar (mark_checked p) _

attribute [local irreducible] Hall.tag

theorem one (h : Folio.Good p k K v Q w) (c : Side K v Q) (z : Booked K Q d g i j) :
    ∃ w' n, mark p ((g,i,j),v,w) = ((v,w'),n) ∧ n ≤ Folio.charge p+22 ∧
      Folio.Good p k K v (hit Q (g,i,j)) w' ∧ w'.1 = w.1 := by
  have u := z.1
  have e := Hall.issued h u _ _ z.2.1
  obtain ⟨_,_,l⟩ := h.held u
  obtain ⟨i₀,j₀⟩ := l.good.range e
  obtain ⟨w',n,y,r,a,b⟩ := Hall.tag_spec h u i₀ j₀
  rw [c _ u] at y
  exact ⟨w',n,by simp only [mark,Cost.frame,y],r,a,b⟩

attribute [local irreducible] mark

theorem span (h : Folio.Good p k K v Q w) (c : Side K v Q)
    (z : ∀ g i j, (g,i,j) ∈ l → Booked K Q d g i j) :
    ∃ w' n, Each.applyAll (mark p) l (v,w) = ((v,w'),n) ∧
      n ≤ (Folio.charge p+23)*l.length ∧ Folio.Good p k K v (marked Q l) w' ∧
      w'.1 = w.1 := by
  induction l generalizing Q w with
  | nil => exact ⟨w,0,rfl,Nat.zero_le _,by rwa [marked_nil],rfl⟩
  | cons x l ih =>
    rcases x with ⟨g,i,j⟩
    obtain ⟨w₁,m,o,a,g₁,f⟩ := one h c (z g i j List.mem_cons_self)
    obtain ⟨w₂,n,b,r,g₂,t⟩ := ih g₁ (hit_side c _) (by
      intro x s t k
      exact (hit_book ..).mpr (z _ _ _ (List.mem_cons_of_mem _ k)))
    refine ⟨w₂,m+n+1,?_,?_,by rwa [marked_cons],t.trans f⟩
    · simp only [Each.applyAll,Cost.bind,o,b]
    rw [List.length_cons,Nat.mul_succ]
    omega

variable {A : Roll}

theorem load_spec (h : Folio.Good p k K v Q w) (c : Side K v Q)
    (z : Listed K d Q A.toList) :
    ∃ w' n, load p (A,v,w) = ((A,v,w'),n) ∧ n ≤ 4+(Folio.charge p+26)*A.size ∧
      Folio.Good p k K v (marked Q A.toList) w' ∧ w'.1 = w.1 := by
  obtain ⟨w',n,o,a,g,f⟩ := span h c (fun g i j => (z g i j).mp)
  rw [Array.length_toList] at a
  unfold load
  rw [Each.run_eq,o]
  refine ⟨_,_,rfl,?_,g,f⟩
  rw [Nat.add_mul] at a ⊢
  omega

end GMP.Search.Sweep

/-!
# Why every untouched graph can skip the day
-/

namespace GMP.Search.Sweep

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Token} {a₀ : Token}

def Calm (K d x : ℕ) (Q : ℕ → Card) (J : Mini.Rel) :=
  ∀ g < K, Stable (Q g) d x J

def Gap (K d f : ℕ) (Q : ℕ → Card) :=
  ∀ g < K, ∀ ⦃i j⦄, (Q g).b.edges i j → d < (Q g).b.date i j → f ≤ (Q g).b.date i j

def Absent (g : ℕ) (l : List Token) := ∀ i j, (g,i,j) ∉ l

structure Ready (K d x f : ℕ) (Q : ℕ → Card) (J : Mini.Rel) (l : List Token) : Prop where
  valid : ∀ a ∈ l, a.1 < K
  openRow : ∀ g < K, Timed ((Q g).atTime f) d x J
  done : ∀ g < K, Absent g l → Stable (Q g) f 0 J

theorem ready (h : Folio.Good p k K v Q w) (e : d < f) (gap : Gap K d f Q)
    (c : Calm K d x Q J) (z : Listed K f Q l) :
    Ready K d x f (marked Q l) J l := by
  have valid : ∀ a ∈ l, a.1 < K := by
    rintro ⟨g,i,j⟩ t
    exact ((z _ _ _).mp t).1
  have old : ∀ g < K, ((marked Q l g).atTime f).stage.Timely ((marked Q l g).atTime f).b := by
    intro g u
    have y := c g u
    refine Cert.stamp_eligible (d:=d) (x:=x) (J:=J) (Cert.Clock.front y.1 f) ?_ ?_
    · intro i j _ _
      change (Q g).stage.due i j ∨ (g,i,j) ∈ l ↔ (Q g).stage.issued i j ∧ (Q g).b.date i j = f
      rw [z g i j,Booked,and_iff_right u,or_iff_right (y.2.1 i j)]
    intro i j m a
    exact gap g u m a
  refine ⟨valid,fun g u => .inl ⟨Cert.Clock.front (c g u).1 f,old g u⟩,?_⟩
  intro g u a
  obtain ⟨_,_,v⟩ := h.held u
  have eq : marked Q l g = Q g := by
    have clear : (fun i j => (Q g).stage.due i j ∨ (g,i,j) ∈ l) = (Q g).stage.due := by
      funext i j
      exact propext (or_iff_left (a _ _))
    simp only [marked,Labeled,clear,Card.record,Card.replace]
  have t := old g u
  rw [eq] at t ⊢
  have r := (c _ u).atTime f
  exact ⟨by
    have m := Cert.noAgenda r.1 (v.atTime f).stored r.2 e t
    exact Cert.Clock.front m (Q g).b.day,(c _ u).2⟩

theorem Ready.after (h : Ready K d x f Q J ((g,i,j)::l))
    (u : Stable q f 0 (combine J Y)) : Ready K d x f (Function.update Q g q) (combine J Y) l := by
  have inc : Included J (combine J Y) := fun _ _ e => .inl e
  refine ⟨fun _ m => h.valid _ (List.mem_cons_of_mem _ m),?_,?_⟩
  · intro t b
    by_cases w : t = g
    · subst t
      rw [Function.update_self]
      exact .inr (u.atTime f)
    rw [Function.update_of_ne w]
    exact (h.openRow t b).mono inc
  intro t b a
  by_cases w : t = g
  · subst t
    rwa [Function.update_self]
  rw [Function.update_of_ne w]
  have skip : Absent t ((g,i,j)::l) := by
    intro i j q
    rcases List.mem_cons.mp q with e|e
    · exact w (congrArg Prod.fst e)
    exact a i j e
  exact (h.done _ b skip).mono inc le_rfl

end GMP.Search.Sweep

/-!
# One scan, silent repetitions, and application to the remaining triggers
-/

namespace GMP.Search.Sweep

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Token} {a₀ : Token}

def Same (Q R : ℕ → Card) := ∀ g, ∃ t, R g = (Q g).record t
theorem Same.refl (Q : ℕ → Card) : Same Q Q := fun _ => ⟨_,rfl⟩
theorem Same.side (s : Same Q R) (c : Side K v Q) : Side K v R := by
  intro g h
  obtain ⟨_,e⟩ := s g
  rw [e]; exact c _ h

theorem Same.trans (a : Same Q R) (b : Same R S) : Same Q S := by
  intro g
  obtain ⟨u,e⟩ := a g
  obtain ⟨t,f⟩ := b g
  exact ⟨t,by rw [f,e]; rfl⟩

theorem Same.marked (Q : ℕ → Card) (l : List Token) : Same Q (Sweep.marked Q l) :=
  fun _ => ⟨_,rfl⟩

theorem Same.step (h : ∃ t, q = (Q g).record t) : Same Q (Function.update Q g q) := by
  intro i
  by_cases p : i = g
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne p]
  exact ⟨_,rfl⟩

def process (p : Library X) (z : Token × Head × Book X) :=
  Cost.frame (Hall.day p) (z.2.1,z.2.2,z.1.1,z.2.1)

def run (p : Library X) := Each.run (process p) (0,0,0)

theorem process_checked (p : Library X) : Checked Bit (process p) := by
  unfold process; certify_cost [Hall.day_checked p]

theorem run_checked (p : Library X) : Checked Bit (run p) :=
  Each.checked scalar (process_checked p) _

theorem combine_assoc (J Y T : Mini.Rel) : combine (combine J Y) T = combine J (combine Y T) := by
  funext i j
  exact propext or_assoc

theorem combine_none (J : Mini.Rel) : combine J Hall.none = J := by
  funext i j
  exact propext (or_iff_left id)

attribute [local irreducible] Hall.day

theorem many (a : Folio.Good p k K v Q w) (u : Side K v Q) (e : d < f)
    (c : Ready K d x f Q J l) (r : ℕ) (M : Mail) :
    ∃ w' R Y N n,
      Each.applyAll (process p) l ((v,f),w,M) = (((v,f),w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Same Q R ∧
      Calm K f 0 R (combine J Y) ∧ Span K f Q R Y M N ∧
      n+bill K r R N ≤ (Folio.charge p+286)*l.length+bill K r Q M := by
  induction l generalizing Q J w M with
  | nil =>
    refine ⟨w,Q,Hall.none,M,0,rfl,rfl,a,.refl _,?_,.refl ..,by simp⟩
    rw [combine_none]
    exact fun _ m => c.done _ m (by simp [Absent])
  | cons t l ih =>
    rcases t with ⟨g,i,j⟩
    have y : g < K := c.valid _ List.mem_cons_self
    obtain ⟨w₁,M₁,q,Y,m,y₁,w₀,a₁,z,h,r₁,k₁⟩ := Hall.day_spec a y (c.openRow _ y) e r M
    rw [u _ y] at y₁
    have s := Same.step z
    obtain ⟨w₂,R,T,N,n,y₂,w₁',b,s',c',t',k₂⟩ := ih a₁ (s.side u) (c.after h) M₁
    refine ⟨w₂,R,combine Y T,N,m+n+1,?_,w₁'.trans w₀,b,s.trans s',?_,r₁.trans t',?_⟩
    · simp only [Each.applyAll,process,Cost.bind,Cost.frame,y₁]
      exact congrArg (fun z => (z.1,m+z.2+1)) y₂
    · rwa [combine_assoc] at c'
    rw [List.length_cons,Nat.mul_succ]
    omega

end GMP.Search.Sweep

/-!
# The full two-pass precomputation on an opening date
-/

namespace GMP.Search.Sweep

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Token} {a₀ : Token}

variable {A : Roll}

def both (p : Library X) (z : Roll × Head × Book X) :=
  Cost.bind (Cost.frame (load p) ((z.2.1.2,z.2.2.2),z.1,z.2.1.1,z.2.2.1)) fun u =>
  Cost.bind (run p (u.2.1,(u.2.2.1,u.1.1),u.2.2.2,u.1.2)) fun z =>
  ret z.2.2

theorem both_checked (p : Library X) : Checked Bit (both p) := by
  unfold both; certify_cost [load_checked p,run_checked p]

theorem run_spec (a : Folio.Good p k K v Q w) (u : Side K v Q) (e : d < f)
    (c : Ready K d x f Q J A.toList) (r : ℕ) (M : Mail) :
    ∃ w' R Y N n, run p (A,(v,f),w,M) = ((A,(v,f),w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Same Q R ∧
      Calm K f 0 R (combine J Y) ∧ Span K f Q R Y M N ∧
      n+bill K r R N ≤ 4+(Folio.charge p+289)*A.size+bill K r Q M := by
  obtain ⟨w',R,Y,N,n,y,m,b,s',c',t',k'⟩ := many a u e c r M
  rw [Array.length_toList,Nat.add_mul] at k'
  refine ⟨w',R,Y,N,n+4+3*A.size,?_,m,b,s',c',t',?_⟩
  · rw [run,Each.run_eq,y]
  rw [Nat.add_mul]
  omega

def rate (p : Library X) := 2*Folio.charge p+315

attribute [local irreducible] load run

theorem both_spec (a : Folio.Good p k K v Q w) (u : Side K v Q) (e : d < f)
    (gap : Gap K d f Q) (c : Calm K d x Q J) (z : Listed K f Q A.toList)
    (r : ℕ) (M : Mail) :
    ∃ w' R Y N n, both p (A,(v,f),w,M) = ((w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Same Q R ∧
      Calm K f 0 R (combine J Y) ∧ Span K f Q R Y M N ∧
      n+bill K r R N ≤ 10+rate p*A.size+bill K r Q M := by
  obtain ⟨w₁,n,t,l,b,m⟩ := load_spec a u z
  have s := Same.marked Q A.toList
  obtain ⟨w',R,Y,N,j,y,v₁,b',s',c',t',k'⟩ :=
    run_spec b (s.side u) e (ready a e gap c z) r M
  refine ⟨w',R,Y,N,n+(j+0+1)+1,?_,v₁.trans m,b',s.trans s',c',?_,?_⟩
  · simp only [both,Cost.bind,Cost.frame,t,y,ret]
  · have h := (mark_keep Q A.toList K f M).trans t'
    have r : combine Hall.none Y = Y := by funext i j; exact propext (or_iff_right id)
    rwa [r] at h
  have eq : bill K r (marked Q A.toList) M = bill K r Q M := rfl
  rw [eq] at k'
  rw [Nat.add_mul] at k' l
  rw [rate,Nat.add_mul,Nat.mul_assoc]
  omega

end GMP.Search.Sweep

