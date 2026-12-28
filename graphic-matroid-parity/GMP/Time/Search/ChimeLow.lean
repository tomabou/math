import GMP.Time.Search.SweepPass

/-!
# Membership lists contain distinct rows
-/

namespace GMP.Search.Chime

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

def Absent (g : ℕ) (l : List Pair) := ∀ i, (g,i) ∉ l

def Simple (l : List Pair) := (l.map Prod.fst).Nodup

def Request (K d x y : ℕ) (Q : ℕ → Card) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l → g < K ∧ NewHigh ((Q g).atTime d) i x ∧ (Q g).b.index i = y

def Raise (Q R : ℕ → Card) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l → ∃ t C, R g = ((Q g).openAt true i).replace t C

def Fixed (Q R : ℕ → Card) (l : List Pair) :=
  ∀ g, Absent g l → R g = Q g

def Early (d x : ℕ) (Q : ℕ → Card) (J : Mini.Rel) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l → Stable (Q g) d x J

def Start (K d : ℕ) (Q : ℕ → Card) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l → g < K ∧ FreshLamp (Q g) d false i

def Lower (Q R : ℕ → Card) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l → ∃ t P, R g = (((Q g).openAt false i).record t).track P ∧
    ∀ j, P j ↔ (Q g).free j ∧ ¬ hits (Q g).b i j

def Output (Q : ℕ → Card) (l : List Pair) (a : ℕ) :=
  ∃ g i, (g,i) ∈ l ∧ ∃ j, hits (Q g).b i j ∧ (Q g).free j ∧ (Q g).name j = a

def Reports (Q : ℕ → Card) (l : List Pair) (U V : IDs) :=
  ∀ a, a ∈ V ↔ a ∈ U ∨ Output Q l a

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

theorem Simple.cons (h : Simple ((g,i)::l)) : Absent g l ∧ Simple l := by
  rw [Simple,List.map_cons,List.nodup_cons] at h
  exact ⟨fun j m => h.1 (List.mem_map.mpr ⟨(g,j),m,rfl⟩),h.2⟩

theorem Absent.ne (h : Absent g l) (m : (i,j) ∈ l) : i ≠ g :=
  fun e => h _ (e ▸ m)

theorem Absent.cons (h : Absent g ((i,j)::l)) : g ≠ i ∧ Absent g l :=
  ⟨by rintro rfl; exact h j List.mem_cons_self,fun _ d => h _ (List.mem_cons_of_mem _ d)⟩

theorem Request.tail (h : Request K d x y Q ((g,i)::l)) (f : Absent g l) (q : Card) :
    Request K d x y (Function.update Q g q) l := by
  intro t u m
  rw [Function.update_of_ne (f.ne m)]
  exact h _ _ (List.mem_cons_of_mem _ m)

theorem Start.tail (h : Start K d Q ((g,i)::l)) (f : Absent g l) (q : Card) :
    Start K d (Function.update Q g q) l := by
  intro t u m
  rw [Function.update_of_ne (f.ne m)]
  exact h _ _ (List.mem_cons_of_mem _ m)

theorem Early.tail (h : Early d x Q J ((g,i)::l)) (f : Absent g l) (q : Card) (Y : Mini.Rel) :
    Early d x (Function.update Q g q) (combine J Y) l := by
  intro t u m
  rw [Function.update_of_ne (f.ne m)]
  exact (h _ _ (List.mem_cons_of_mem _ m)).mono (fun _ _ z => .inl z) le_rfl

theorem Fixed.cons (h : Fixed (Function.update Q g q) R l) (i : ℕ) :
    Fixed Q R ((g,i)::l) := by
  intro t u
  rw [h _ u.cons.2,Function.update_of_ne u.cons.1]

theorem Raise.cons (h : Raise (Function.update Q g q) R l)
    (f : Fixed (Function.update Q g q) R l) (n : Absent g l)
    (t : ∃ a C, q = ((Q g).openAt true i).replace a C) :
    Raise Q R ((g,i)::l) := by
  intro a b m
  rcases List.mem_cons.mp m with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [f _ n,Function.update_self]
    exact t
  have r := h _ _ e
  rwa [Function.update_of_ne (n.ne e)] at r

end GMP.Search.Chime

/-!
# Lifting single records to activation-list guarantees
-/

namespace GMP.Search.Chime

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

theorem Lower.cons (h : Lower (Function.update Q g q) R l)
    (f : Fixed (Function.update Q g q) R l) (n : Absent g l)
    (t : ∃ a P, q = (((Q g).openAt false i).record a).track P ∧ Reached (Q g) i U V P) :
    Lower Q R ((g,i)::l) := by
  intro a b m
  rcases List.mem_cons.mp m with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [f _ n,Function.update_self]
    obtain ⟨a,P,k,v⟩ := t
    exact ⟨a,P,k,v.left⟩
  have r := h _ _ e
  rwa [Function.update_of_ne (n.ne e)] at r

theorem Reports.cons {W : IDs} (h : Reports (Function.update Q g q) l V W) (n : Absent g l)
    (t : ∃ a P, q = (((Q g).openAt false i).record a).track P ∧ Reached (Q g) i U V P) :
    Reports Q ((g,i)::l) U W := by
  obtain ⟨_,_,_,r⟩ := t
  intro a
  rw [h,r.outputs,or_assoc]
  apply or_congr Iff.rfl
  constructor
  · rintro (d|⟨x,y,m,w⟩)
    · exact ⟨_,_,List.mem_cons_self,d⟩
    rw [Function.update_of_ne (n.ne m)] at w
    exact ⟨x,y,List.mem_cons_of_mem _ m,w⟩
  rintro ⟨x,y,m,w⟩
  rcases List.mem_cons.mp m with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .inl w
  exact .inr ⟨x,y,e,by rwa [Function.update_of_ne (n.ne e)]⟩

theorem side_update (h : Side K v Q) (e : q.b.up = (Q g).b.up) :
    Side K v (Function.update Q g q) := by
  intro t w
  by_cases z : t = g
  · subst t
    rw [Function.update_self,e,h _ w]
  rw [Function.update_of_ne z,h _ w]

theorem calm_update (h : Calm K d x Q J) (s : Stable q d x I) (z : Included J I) :
    Calm K d x (Function.update Q g q) I := by
  intro t w
  by_cases e : t = g
  · subst t
    rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact (h _ w).mono z le_rfl

def applyAt (p : Library X) (z : Pair × Head × Book X) :=
  Cost.frame (Hall.turn p) (z.2.1,z.2.2,z.1.1,z.2.1.1,z.2.1.2,z.1.2)

def rise (p : Library X) := Each.run (applyAt p) (0,0)

def send (p : Library X) (z : Pair × Bool × Pack X) :=
  Cost.frame (Hall.activate p) (z.2.1,z.2.2,z.1.1,z.2.1,z.1.2)

def lower (p : Library X) := Each.run (send p) (0,0)

theorem applyAt_checked (p : Library X) : Checked Bit (applyAt p) := by
  unfold applyAt; certify_cost [Hall.turn_checked p]

theorem rise_checked (p : Library X) : Checked Bit (rise p) :=
  Each.checked (.pair .index .index) (applyAt_checked p) _

theorem send_checked (p : Library X) : Checked Bit (send p) := by
  unfold send; certify_cost [Hall.activate_checked p]

theorem lower_checked (p : Library X) : Checked Bit (lower p) :=
  Each.checked (.pair .index .index) (send_checked p) _

end GMP.Search.Chime

/-!
# All memberships of a newly active high key
-/

namespace GMP.Search.Chime

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

attribute [local irreducible] Hall.turn Hall.activate

theorem seq_high (a : Folio.Good p k K v Q w) (u : Side K v Q)
    (s : Simple l) (e : Early d x Q J l) (c : Calm K d y Q J)
    (h : Request K d x y Q l) (r : ℕ) (M : Mail) :
    ∃ w' R Y N n,
      Each.applyAll (applyAt p) l ((v,d),w,M) = (((v,d),w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Side K v R ∧
      Raise Q R l ∧ Fixed Q R l ∧ Calm K d y R (combine J Y) ∧
      Span K d Q R Y M N ∧ (∀ i j, Y i j → y = i) ∧
      n+bill K r R N ≤ (Folio.charge p+572)*l.length+bill K r Q M := by
  induction l generalizing Q J w M with
  | nil =>
    exact ⟨w,Q,Hall.none,M,0,rfl,rfl,a,u,by simp [Raise],fun _ _ => rfl,
      by rwa [combine_none],.refl ..,fun _ _ z => z.elim,by simp⟩
  | cons t l ih =>
    rcases t with ⟨g,i⟩
    obtain ⟨b,e₀,e₁⟩ := h g i List.mem_cons_self
    obtain ⟨w₁,M₁,q,Y,m,y₁,w₀,a₁,z,q₀,r₁,k₁,l₁⟩ :=
      Hall.turn_spec a b (e _ _ List.mem_cons_self) e₀ r M
    rw [u _ b] at y₁
    rw [e₁] at q₀
    have side : q.b.up = (Q g).b.up := by obtain ⟨_,_,rfl⟩ := z; rfl
    have sub := s.cons.1
    obtain ⟨w₂,R,T,N,n,y₂,w₁',a₂,s₂,h₂,f₂,q₂,r₂,k₂,l₂⟩ :=
      ih a₁ (side_update u side) s.cons.2 (e.tail sub q Y)
        (calm_update c q₀ (fun _ _ t => .inl t)) (h.tail sub q) M₁
    refine ⟨w₂,R,combine Y T,N,m+n+1,?_,w₁'.trans w₀,a₂,s₂,h₂.cons f₂ sub z,
      f₂.cons i,?_,r₁.trans r₂,?_,?_⟩
    · simp only [Each.applyAll,applyAt,Cost.bind,Cost.frame,y₁]
      exact congrArg (fun z => (z.1,m+z.2+1)) y₂
    · rwa [combine_assoc] at q₂
    · exact fun _ _ t => t.elim (fun t => e₁.symm.trans (k₁ _ _ t)) (k₂ _ _)
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem rise_spec (a : Folio.Good p k K v Q w) (u : Side K v Q) (s : Simple A.toList)
    (c : Calm K d x Q J) (h : Request K d x y Q A.toList)
    (l : x ≤ y) (r : ℕ) (M : Mail) :
    ∃ w' R Y N n, rise p (A,(v,d),w,M) = ((A,(v,d),w',N),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Side K v R ∧
      Raise Q R A.toList ∧ Fixed Q R A.toList ∧ Calm K d y R (combine J Y) ∧
      Span K d Q R Y M N ∧ (∀ i j, Y i j → y = i) ∧
      n+bill K r R N ≤ 4+(Folio.charge p+575)*A.size+bill K r Q M := by
  have e : Early d x Q J A.toList := fun _ _ z => c _ (h _ _ z).1
  have c' : Calm K d y Q J := fun _ z => (c _ z).mono (.refl _) l
  obtain ⟨w',R,Y,N,n,f,b,v,g,r₀,f₀,c₀,s₀,k₀,l₀⟩ := seq_high a u s e c' h r M
  rw [Array.length_toList,Nat.add_mul] at l₀
  unfold rise
  rw [Each.run_eq,f]
  refine ⟨_,R,Y,N,_,rfl,b,v,g,r₀,f₀,c₀,s₀,k₀,?_⟩
  rw [Nat.add_mul]
  omega

end GMP.Search.Chime

/-!
# A complete low scan with all Grow outputs
-/

namespace GMP.Search.Chime

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

attribute [local irreducible] Hall.turn Hall.activate

theorem seq_low (a : Folio.Good p k K v Q w) (u : Side K v Q)
    (s : Simple l) (c : Calm K d x Q J) (h : Start K d Q l)
    (r : ℕ) (M : Mail) (U : IDs) :
    ∃ w' R N V n, Each.applyAll (send p) l (v,(w,M),U) = ((v,(w',N),V),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Side K v R ∧
      Lower Q R l ∧ Fixed Q R l ∧ Calm K d x R J ∧
      Span K d Q R Hall.none M N ∧ Reports Q l U V ∧
      n+bill K r R N+r*V.size ≤ (Folio.charge p+401)*l.length+bill K r Q M+r*U.size := by
  induction l generalizing Q w M U with
  | nil =>
    exact ⟨w,Q,M,U,0,rfl,rfl,a,u,by simp [Lower],fun _ _ => rfl,c,.refl ..,
      by simp [Reports,Output],by simp⟩
  | cons t l ih =>
    rcases t with ⟨g,i⟩
    obtain ⟨b,e⟩ := h g i List.mem_cons_self
    obtain ⟨w₁,M₁,U₁,q,m,y₁,w₀,a₁,z,q₀,r₁,l₁⟩ :=
      Hall.activate_spec a b (c _ b) e r M U
    rw [u _ b] at y₁
    have side : q.b.up = (Q g).b.up := by obtain ⟨_,_,rfl,_⟩ := z; rfl
    have sub := s.cons.1
    obtain ⟨w₂,R,N,V,n,y₂,w₁',a₂,s₂,h₂,f₂,q₂,r₂,k₂,l₂⟩ :=
      ih a₁ (side_update u side) s.cons.2
        (calm_update c q₀ (.refl _)) (h.tail sub q) M₁ U₁
    refine ⟨w₂,R,N,V,m+n+1,?_,w₁'.trans w₀,a₂,s₂,h₂.cons f₂ sub z,
      f₂.cons i,q₂,r₁.follow r₂,k₂.cons sub z,?_⟩
    · simp only [Each.applyAll,send,Cost.bind,Cost.frame,y₁]
      exact congrArg (fun z => (z.1,m+z.2+1)) y₂
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem lower_spec (a : Folio.Good p k K v Q w) (u : Side K v Q) (s : Simple A.toList)
    (c : Calm K d x Q J) (h : Start K d Q A.toList)
    (r : ℕ) (M : Mail) (U : IDs) :
    ∃ w' R N V n, lower p (A,v,(w,M),U) = ((A,v,(w',N),V),n) ∧
      w'.1 = w.1 ∧ Folio.Good p k K v R w' ∧ Side K v R ∧
      Lower Q R A.toList ∧ Fixed Q R A.toList ∧ Calm K d x R J ∧
      Span K d Q R Hall.none M N ∧ Reports Q A.toList U V ∧
      n+bill K r R N+r*V.size ≤ 4+(Folio.charge p+404)*A.size+bill K r Q M+r*U.size := by
  obtain ⟨w',R,N,V,n,f,b,v,g,r₀,f₀,c₀,s₀,k₀,l₀⟩ := seq_low a u s c h r M U
  rw [Array.length_toList,Nat.add_mul] at l₀
  unfold lower
  rw [Each.run_eq,f]
  refine ⟨_,R,N,V,_,rfl,b,v,g,r₀,f₀,c₀,s₀,k₀,?_⟩
  rw [Nat.add_mul]
  omega

end GMP.Search.Chime

